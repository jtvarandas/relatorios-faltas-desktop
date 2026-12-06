#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Relatórios de Faltas — v4.0

Lê o «Extrato de Faltas da Turma» (PDF exportado do Inovar), gera um relatório
individual de faltas injustificadas para cada aluno e envia-o por email ao
respetivo Encarregado de Educação.

Funciona em macOS (Apple Silicon e Intel) e Windows.
Dependências: customtkinter, openpyxl, pdfplumber, reportlab, keyring, certifi
"""

from __future__ import annotations

import atexit
import logging
import logging.handlers
import os
import queue
import re
import shutil
import smtplib
import socket
import sqlite3
import ssl
import string
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata
from contextlib import contextmanager
from dataclasses import dataclass, field
from datetime import datetime
from email.message import EmailMessage
from email.utils import formataddr, formatdate, make_msgid
from typing import Callable, Dict, List, Optional, Tuple
from xml.sax.saxutils import escape as xml_escape

import tkinter as tk
from tkinter import filedialog, messagebox

import customtkinter as ctk

from reportlab.lib import colors
from reportlab.lib.enums import TA_LEFT
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.units import cm
from reportlab.pdfgen import canvas as rl_canvas
from reportlab.platypus import KeepTogether, Paragraph, SimpleDocTemplate, Spacer, Table, TableStyle
from reportlab.platypus.flowables import HRFlowable

try:
    import keyring
    KEYRING_AVAILABLE = True
except ImportError:
    KEYRING_AVAILABLE = False


APP_NAME = "Relatórios de Faltas"
APP_VERSION = "4.0"
APP_AUTHOR = "@Varandas"

IS_MAC = sys.platform == "darwin"
IS_WIN = os.name == "nt"
MOD_KEY = "Command" if IS_MAC else "Control"


# ══════════════════════════════════════════════════════════════════════
#  Utilitários
# ══════════════════════════════════════════════════════════════════════

def app_data_dir() -> str:
    """Pasta de dados da aplicação (mantém a mesma pasta das versões anteriores)."""
    override = os.environ.get("RELATORIOS_FALTAS_DATA_DIR")
    if override:
        base = override
    elif IS_WIN:
        base = os.path.join(os.environ.get("APPDATA") or os.path.expanduser("~"), "RelatoriosFaltasV4")
    elif IS_MAC:
        base = os.path.expanduser("~/Library/Application Support/RelatoriosFaltasV4")
    else:
        base = os.path.join(os.environ.get("XDG_DATA_HOME") or os.path.expanduser("~/.local/share"),
                            "RelatoriosFaltasV4")
    os.makedirs(base, exist_ok=True)
    return base


def resource_path(relative: str) -> str:
    """Caminho para ficheiros incluídos na aplicação (funciona também dentro do .app/.exe)."""
    base = getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__)))
    return os.path.join(base, relative)


LOG_PATH = os.path.join(app_data_dir(), "relatorios_faltas.log")
log = logging.getLogger("relatorios_faltas")
if not log.handlers:
    _handler = logging.handlers.RotatingFileHandler(LOG_PATH, maxBytes=1_000_000, backupCount=1, encoding="utf-8")
    _handler.setFormatter(logging.Formatter("%(asctime)s %(levelname)s %(message)s"))
    log.addHandler(_handler)
    log.setLevel(logging.INFO)


def strip_accents(text: str) -> str:
    normalized = unicodedata.normalize("NFD", text)
    return "".join(ch for ch in normalized if unicodedata.category(ch) != "Mn")


def safe_filename(text: str) -> str:
    """'Simão Silva' -> 'Simao_Silva'"""
    name = strip_accents(text).replace(" ", "_")
    return re.sub(r"[^\w\-]", "", name) or "aluno"


EMAIL_RE = re.compile(r"^[^@\s,;<>]+@[^@\s,;<>]+\.[^@\s,;<>]+$")


def split_emails(value: str) -> List[str]:
    """Aceita vários emails separados por ';', ',' ou espaços."""
    return [e for e in re.split(r"[;,\s]+", value or "") if e]


def emails_valid(value: str) -> bool:
    emails = split_emails(value)
    return bool(emails) and all(EMAIL_RE.match(e) for e in emails)


class _SafeDict(dict):
    def __missing__(self, key):
        return "{" + key + "}"


def fill_template(text: str, values: Dict[str, object]) -> str:
    """Substitui {placeholders} sem rebentar com chavetas soltas ou nomes desconhecidos."""
    try:
        return string.Formatter().vformat(text, (), _SafeDict(values))
    except (ValueError, IndexError, AttributeError):
        out = text
        for key, val in values.items():
            out = out.replace("{" + key + "}", str(val))
        return out


def normalize_discipline(name: str) -> str:
    """'L.E. I - Inglês (Continuação)' -> 'ingles'  ·  'Físico-Química' -> 'fisico quimica'"""
    n = strip_accents(name or "").lower()
    n = re.sub(r"\([^)]*\)", " ", n)
    n = re.sub(r"^\s*l\.?\s*e\.?\s*i{1,3}\s*-\s*", "", n)
    return re.sub(r"[^a-z0-9]+", " ", n).strip()


def format_limit(value: Optional[float]) -> str:
    if value is None:
        return ""
    return str(int(value)) if float(value).is_integer() else f"{value:g}".replace(".", ",")


def open_path(path: str):
    """Abre um ficheiro/pasta com a aplicação predefinida do sistema."""
    if IS_WIN:
        os.startfile(path)  # type: ignore[attr-defined]
    elif IS_MAC:
        subprocess.run(["open", path], check=False)
    else:
        subprocess.run(["xdg-open", path], check=False)


def elide(text: str, max_chars: int) -> str:
    text = text or ""
    return text if len(text) <= max_chars else text[: max_chars - 1].rstrip() + "…"


# ══════════════════════════════════════════════════════════════════════
#  Base de dados
# ══════════════════════════════════════════════════════════════════════

DEFAULT_DISCIPLINES = {
    "Português": 8,
    "L.E. I - Inglês": 5,
    "L. E. II - Espanhol": 5,
    "História": 4,
    "Geografia": 4,
    "Matemática": 4,
    "Ciências Naturais": 6,
    "Físico-Química": 6,
    "Educação Visual": 4,
    "Educação Física": 4,
    "Cidadania e Desenvolvimento": 2,
    "Tecnologias de Informação e Comunicação": 2,
}

DEFAULT_TEMPLATES = {
    "normal": {
        "assunto": "Relatório de Faltas - {nome_aluno}",
        "corpo": """Exmo. Encarregado(a) de Educação {nome_ee},

Segue em anexo relatório de faltas do seu educando {nome_aluno}, referente ao período de {periodo}.

Com os melhores cumprimentos,
{nome_dt}""",
    },
    "alerta_metade": {
        "assunto": "ALERTA: Relatório de Faltas - {nome_aluno}",
        "corpo": """Exmo. Encarregado(a) de Educação {nome_ee},

Segue em anexo relatório de faltas do seu educando {nome_aluno}, referente ao período de {periodo}.

ATENÇÃO: O seu educando atingiu metade do limite de faltas em uma ou mais disciplinas.
Por favor, tome conhecimento da situação e acompanhe a assiduidade do seu educando.

Com os melhores cumprimentos,
{nome_dt}""",
    },
    "alerta_limite": {
        "assunto": "URGENTE: Limite de Faltas Atingido - {nome_aluno}",
        "corpo": """Exmo. Encarregado(a) de Educação {nome_ee},

Segue em anexo relatório de faltas do seu educando {nome_aluno}, referente ao período de {periodo}.

ALERTA MÁXIMO: O seu educando atingiu ou ultrapassou o limite de faltas em uma ou mais disciplinas.
Esta situação pode ter consequências na avaliação e aprovação do aluno.

Solicitamos a sua urgente atenção e intervenção neste assunto.

Com os melhores cumprimentos,
{nome_dt}""",
    },
    "inclusivo": {
        "assunto": "Relatório de Faltas - {nome_aluno} (Educação Inclusiva)",
        "corpo": """Exmo. Encarregado(a) de Educação {nome_ee},

Segue em anexo relatório de faltas do seu educando {nome_aluno} (Educação Inclusiva), referente ao período de {periodo}.

Nota: Para alunos abrangidos pela Educação Inclusiva, as faltas são contabilizadas
de acordo com o Plano Educativo Individual (PEI) e legislação específica.

Com os melhores cumprimentos,
{nome_dt}""",
    },
}

STUDENT_FIELDS = ("processo", "numero", "nome_aluno", "nome_ee", "email_ee", "ano", "turma", "is_inclusivo")


class DatabaseManager:
    """Gestor da base de dados SQLite (compatível com as versões anteriores)."""

    def __init__(self, db_path: Optional[str] = None):
        self.db_path = db_path or os.path.join(app_data_dir(), "relatorios_faltas.db")
        self.init_database()

    @contextmanager
    def _connect(self):
        conn = sqlite3.connect(self.db_path, timeout=10)
        try:
            yield conn
            conn.commit()
        finally:
            conn.close()

    def init_database(self):
        with self._connect() as conn:
            cur = conn.cursor()
            cur.execute("""
                CREATE TABLE IF NOT EXISTS alunos (
                    processo INTEGER PRIMARY KEY,
                    numero INTEGER,
                    nome_aluno TEXT NOT NULL,
                    nome_ee TEXT,
                    email_ee TEXT,
                    ano TEXT,
                    turma TEXT,
                    is_inclusivo INTEGER DEFAULT 0
                )""")
            cur.execute("""
                CREATE TABLE IF NOT EXISTS disciplinas (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    nome TEXT UNIQUE NOT NULL,
                    limite_faltas REAL NOT NULL
                )""")
            cur.execute("CREATE TABLE IF NOT EXISTS configuracoes (chave TEXT PRIMARY KEY, valor TEXT)")
            cur.execute("""
                CREATE TABLE IF NOT EXISTS templates_mensagem (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    tipo TEXT NOT NULL UNIQUE,
                    assunto TEXT,
                    corpo TEXT NOT NULL
                )""")
            # Bases de dados muito antigas não tinham o campo is_inclusivo
            cols = [r[1] for r in cur.execute("PRAGMA table_info(alunos)")]
            if "is_inclusivo" not in cols:
                cur.execute("ALTER TABLE alunos ADD COLUMN is_inclusivo INTEGER DEFAULT 0")

            # Disciplinas padrão só na primeira utilização (antes voltavam sempre a aparecer)
            if cur.execute("SELECT COUNT(*) FROM disciplinas").fetchone()[0] == 0:
                cur.executemany("INSERT OR IGNORE INTO disciplinas (nome, limite_faltas) VALUES (?, ?)",
                                list(DEFAULT_DISCIPLINES.items()))
            for tipo, tpl in DEFAULT_TEMPLATES.items():
                cur.execute("INSERT OR IGNORE INTO templates_mensagem (tipo, assunto, corpo) VALUES (?, ?, ?)",
                            (tipo, tpl["assunto"], tpl["corpo"]))

    # ── Templates ──
    def get_template(self, tipo: str) -> Optional[Dict[str, str]]:
        with self._connect() as conn:
            row = conn.execute("SELECT assunto, corpo FROM templates_mensagem WHERE tipo = ?", (tipo,)).fetchone()
        return {"assunto": row[0] or "", "corpo": row[1]} if row else None

    def update_template(self, tipo: str, assunto: str, corpo: str):
        with self._connect() as conn:
            conn.execute("INSERT OR REPLACE INTO templates_mensagem (tipo, assunto, corpo) VALUES (?, ?, ?)",
                         (tipo, assunto, corpo))

    def restore_template(self, tipo: str):
        default = DEFAULT_TEMPLATES.get(tipo)
        if default:
            self.update_template(tipo, default["assunto"], default["corpo"])

    # ── Alunos ──
    @staticmethod
    def _row_to_student(row) -> Dict:
        student = dict(zip(STUDENT_FIELDS, row))
        student["is_inclusivo"] = int(student.get("is_inclusivo") or 0)
        for key in ("nome_ee", "email_ee", "ano", "turma"):
            student[key] = student.get(key) or ""
        return student

    def get_all_students(self) -> List[Dict]:
        with self._connect() as conn:
            rows = conn.execute(f"SELECT {', '.join(STUDENT_FIELDS)} FROM alunos ORDER BY numero, nome_aluno").fetchall()
        return [self._row_to_student(r) for r in rows]

    def count_students(self) -> int:
        with self._connect() as conn:
            return conn.execute("SELECT COUNT(*) FROM alunos").fetchone()[0]

    def get_student_by_processo(self, processo: int) -> Optional[Dict]:
        with self._connect() as conn:
            row = conn.execute(f"SELECT {', '.join(STUDENT_FIELDS)} FROM alunos WHERE processo = ?",
                               (processo,)).fetchone()
        return self._row_to_student(row) if row else None

    def save_student(self, student: Dict):
        values = [student.get(k) for k in STUDENT_FIELDS]
        with self._connect() as conn:
            conn.execute(f"INSERT OR REPLACE INTO alunos ({', '.join(STUDENT_FIELDS)}) "
                         f"VALUES ({', '.join('?' * len(STUDENT_FIELDS))})", values)

    def update_student(self, processo: int, **fields):
        fields = {k: v for k, v in fields.items() if k in STUDENT_FIELDS and k != "processo"}
        if not fields:
            return
        with self._connect() as conn:
            conn.execute(f"UPDATE alunos SET {', '.join(f'{k} = ?' for k in fields)} WHERE processo = ?",
                         list(fields.values()) + [processo])

    def delete_student(self, processo: int):
        with self._connect() as conn:
            conn.execute("DELETE FROM alunos WHERE processo = ?", (processo,))

    def delete_all_students(self):
        with self._connect() as conn:
            conn.execute("DELETE FROM alunos")

    # ── Importação do Excel ──
    COLUMN_ALIASES = {
        "processo": {"processo", "nprocesso", "noprocesso", "numprocesso", "numeroprocesso", "numerodeprocesso"},
        "numero": {"numero", "n", "no", "num", "numeroaluno", "naluno", "nturma"},
        "nome_aluno": {"nomealuno", "nome", "aluno", "nomedoaluno"},
        "nome_ee": {"nomeee", "ee", "encarregado", "encarregadoeducacao", "encarregadodeeducacao", "nomedoee",
                    "nomeencarregado", "nomeencarregadoeducacao"},
        "email_ee": {"emailee", "email", "emaildoee", "emailencarregado", "mail", "correioeletronico"},
        "is_inclusivo": {"inclusivo", "ei", "educacaoinclusiva"},
    }

    @staticmethod
    def _norm_header(value) -> str:
        return re.sub(r"[^a-z0-9]", "", strip_accents(str(value or "")).lower())

    @staticmethod
    def _to_int(value) -> Optional[int]:
        if value is None or str(value).strip() == "":
            return None
        try:
            return int(float(str(value).strip().replace(",", ".")))
        except ValueError:
            return None

    def import_from_excel(self, excel_path: str, ano: str = "", turma: str = "",
                          replace_all: bool = False) -> Tuple[int, int]:
        """Importa alunos de um Excel (.xlsx). Devolve (importados, linhas ignoradas)."""
        from openpyxl import load_workbook

        wb = load_workbook(excel_path, read_only=True, data_only=True)
        try:
            rows = list(wb.worksheets[0].iter_rows(values_only=True))
        finally:
            wb.close()

        colmap: Dict[str, int] = {}
        header_idx = None
        for idx, row in enumerate(rows[:15]):
            found = {}
            for c, cell in enumerate(row):
                key = self._norm_header(cell)
                for field_name, aliases in self.COLUMN_ALIASES.items():
                    if key in aliases and field_name not in found:
                        found[field_name] = c
            if "processo" in found and "nome_aluno" in found:
                colmap, header_idx = found, idx
                break
        if header_idx is None:
            raise ValueError("Não encontrei as colunas «Processo» e «Nome_Aluno» no Excel.\n\n"
                             "Colunas esperadas: Processo, Numero, Nome_Aluno, Nome_EE, Email_EE "
                             "(e opcionalmente Inclusivo).")

        def cell(row, name):
            c = colmap.get(name)
            return row[c] if c is not None and c < len(row) else None

        students, skipped = [], 0
        for pos, row in enumerate(rows[header_idx + 1:], start=1):
            processo = self._to_int(cell(row, "processo"))
            nome = str(cell(row, "nome_aluno") or "").strip()
            if not processo or not nome:
                if any(v not in (None, "") for v in row):
                    skipped += 1
                continue
            incl_raw = str(cell(row, "is_inclusivo") or "").strip().lower()
            students.append({
                "processo": processo,
                "numero": self._to_int(cell(row, "numero")) or pos,
                "nome_aluno": nome,
                "nome_ee": str(cell(row, "nome_ee") or "").strip(),
                "email_ee": str(cell(row, "email_ee") or "").strip(),
                "ano": ano,
                "turma": turma,
                "is_inclusivo": 1 if incl_raw in ("sim", "s", "yes", "y", "1", "true", "x", "ei") else 0,
            })

        with self._connect() as conn:
            if replace_all:
                conn.execute("DELETE FROM alunos")
            conn.executemany(
                f"INSERT OR REPLACE INTO alunos ({', '.join(STUDENT_FIELDS)}) "
                f"VALUES ({', '.join('?' * len(STUDENT_FIELDS))})",
                [[s[k] for k in STUDENT_FIELDS] for s in students])
        return len(students), skipped

    # ── Disciplinas ──
    def get_all_disciplines(self) -> Dict[str, float]:
        with self._connect() as conn:
            rows = conn.execute("SELECT nome, limite_faltas FROM disciplinas ORDER BY nome").fetchall()
        return {r[0]: r[1] for r in rows}

    def update_discipline(self, nome: str, limite_faltas: float):
        with self._connect() as conn:
            conn.execute("INSERT OR REPLACE INTO disciplinas (nome, limite_faltas) VALUES (?, ?)",
                         (nome, limite_faltas))

    def delete_discipline(self, nome: str):
        with self._connect() as conn:
            conn.execute("DELETE FROM disciplinas WHERE nome = ?", (nome,))

    # ── Configurações ──
    def get_config(self, key: str, default: str = "") -> str:
        with self._connect() as conn:
            row = conn.execute("SELECT valor FROM configuracoes WHERE chave = ?", (key,)).fetchone()
        return row[0] if row and row[0] is not None else default

    def set_config(self, key: str, value: str):
        with self._connect() as conn:
            conn.execute("INSERT OR REPLACE INTO configuracoes (chave, valor) VALUES (?, ?)", (key, value))


class PasswordManager:
    """Guarda a password no Porta-chaves (macOS) / Gestor de Credenciais (Windows)."""

    SERVICE_NAME = "RelatoriosFaltas"

    @staticmethod
    def save_password(username: str, password: str) -> bool:
        if not KEYRING_AVAILABLE:
            return False
        try:
            keyring.set_password(PasswordManager.SERVICE_NAME, username, password)
            return True
        except Exception as e:
            log.warning("Keyring indisponível ao guardar: %s", e)
            return False

    @staticmethod
    def get_password(username: str) -> Optional[str]:
        if not KEYRING_AVAILABLE or not username:
            return None
        try:
            return keyring.get_password(PasswordManager.SERVICE_NAME, username)
        except Exception as e:
            log.warning("Keyring indisponível ao ler: %s", e)
            return None

    @staticmethod
    def delete_password(username: str):
        if KEYRING_AVAILABLE and username:
            try:
                keyring.delete_password(PasswordManager.SERVICE_NAME, username)
            except Exception:
                pass


# ══════════════════════════════════════════════════════════════════════
#  Leitura do PDF (Extrato de Faltas da Turma — Inovar)
# ══════════════════════════════════════════════════════════════════════

@dataclass
class Absence:
    data: str
    tempo: str
    hora: str
    disciplina: str
    tipo: str


@dataclass
class StudentRecord:
    numero: int
    processo: int
    nome: str
    faltas: List[Absence] = field(default_factory=list)            # injustificadas no período do extrato
    resumo: Dict[str, Tuple[int, int]] = field(default_factory=dict)  # disciplina -> (período, total anual)

    @property
    def total_periodo(self) -> int:
        return sum(p for p, _ in self.resumo.values()) if self.resumo else len(self.faltas)

    @property
    def total_anual(self) -> int:
        return sum(t for _, t in self.resumo.values()) if self.resumo else len(self.faltas)

    @property
    def has_unjustified(self) -> bool:
        return bool(self.faltas) or self.total_anual > 0

    def summary_by_discipline(self) -> Dict[str, Tuple[int, int]]:
        """Resumo do PDF; se não existir, conta a partir da listagem."""
        if self.resumo:
            return self.resumo
        out: Dict[str, Tuple[int, int]] = {}
        for f in self.faltas:
            p, t = out.get(f.disciplina, (0, 0))
            out[f.disciplina] = (p + 1, t + 1)
        return out


@dataclass
class ExtractInfo:
    turma: str = ""
    curso: str = ""
    escola: str = ""
    inicio: str = ""
    fim: str = ""
    emitido: str = ""

    @property
    def periodo(self) -> str:
        if self.inicio and self.fim:
            return self.inicio if self.inicio == self.fim else f"{self.inicio} a {self.fim}"
        return ""

    @property
    def turma_label(self) -> str:
        return " — ".join(x for x in (self.turma, self.curso) if x)


@dataclass
class ParsedExtract:
    path: str
    info: ExtractInfo
    students: List[StudentRecord]


class PDFParser:
    """Lê o «Extrato de Faltas da Turma» exportado do Inovar.

    Para cada aluno extrai:
      • a listagem das faltas INJUSTIFICADAS no período do extrato;
      • da tabela «Resumo de Faltas», as colunas Injustificada → Período e Total (acumulado anual).
    """

    RE_STUDENT = re.compile(r"N\.?\s*º\s*:\s*(\d+)\s+N\.?\s*º\s*Processo\s*:\s*(\d+)\s*(.*)$", re.I)
    RE_DATE_START = re.compile(r"^\d{2}/\d{2}/\d{4}\b")
    RE_ABSENCE = re.compile(
        r"^(?P<data>\d{2}/\d{2}/\d{4})\s+"
        r"(?P<tempo>\d+\s*\.?\s*º\s*Tempo)\s*"
        r"(?:\((?P<hora>[^)]*)\)\s*)?"
        r"(?P<disc>.+?)\s+"
        r"(?P<tipo>\S+)\s+"
        r"(?P<estado>Injustificada|Justificada|Recuperada|Controlo\s+Interno|Por\s+justificar)\s*$",
        re.I)
    RE_SUMMARY_ROW = re.compile(r"^(?P<nome>.*?)\s*(?P<nums>(?:\d+|-)(?:\s+(?:\d+|-)){7})\s*$")
    RE_SUMMARY_HEAD = re.compile(r"^(Injustificada\s+Justificada|Disciplina\s*$|Per[ií]odo\s+Total)", re.I)
    RE_FOOTER = re.compile(r"^Impresso em\s*:", re.I)
    RE_HEADER = [
        re.compile(r"^Extrato de faltas da turma", re.I),
        re.compile(r"\b(Primeiro|Segundo|Terceiro)\s+(Semestre|Per[ií]odo)\s*\(", re.I),
        re.compile(r"^Data\s*:", re.I),
        re.compile(r"^\d{5,6}\s*-\s*\S"),
        re.compile(r"^\d+\s*º\s*[A-Z]{1,2}\s*-\s*"),
        re.compile(r"^\d{2}-\d{2}-\d{4}\)?\s*$"),
    ]

    def parse(self, pdf_path: str) -> ParsedExtract:
        import pdfplumber  # importado aqui para a aplicação arrancar mais depressa

        content: List[str] = []
        first_page: List[str] = []
        with pdfplumber.open(pdf_path) as pdf:
            for i, page in enumerate(pdf.pages):
                lines = page.extract_text_lines(strip=True, return_chars=False)
                if i == 0:
                    first_page = [ln["text"] for ln in lines]
                content.extend(self._content_lines(page, lines))

        info = self._parse_info(first_page, content)
        students = self._parse_students(content)
        if not students:
            raise ValueError("Não encontrei alunos neste PDF.\n\n"
                             "Confirme que é o «Extrato de Faltas da Turma» exportado do Inovar.")
        return ParsedExtract(pdf_path, info, students)

    def _content_lines(self, page, lines) -> List[str]:
        """Remove o cabeçalho e o rodapé que se repetem em cada página."""
        height = float(page.height)
        header_bottom, footer_top = None, None
        for ln in lines:
            text = ln["text"].strip()
            if ln["top"] < height * 0.35 and any(r.search(text) for r in self.RE_HEADER):
                header_bottom = max(header_bottom or 0.0, float(ln["bottom"]))
            if ln["top"] > height * 0.75 and self.RE_FOOTER.search(text):
                footer_top = float(ln["top"]) if footer_top is None else min(footer_top, float(ln["top"]))
        out = []
        for ln in lines:
            if header_bottom is not None and float(ln["top"]) < header_bottom:
                continue
            if footer_top is not None and float(ln["top"]) >= footer_top - 0.5:
                continue
            text = ln["text"].strip()
            if text:
                out.append(text)
        return out

    def _parse_info(self, first_page: List[str], all_lines: List[str]) -> ExtractInfo:
        info = ExtractInfo()
        dates = []
        for ln in first_page:
            if self.RE_STUDENT.search(ln):
                break
            m = re.search(r"Impresso em\s*:\s*(\d{2}-\d{2}-\d{4})", ln)
            if m:
                info.emitido = m.group(1)
                continue
            m = re.search(r"(\d+\s*º\s*[A-Z]{1,2})\s*-\s*(.+?)\s*(?:\(DL[^)]*\))?\s*(?:\d{2}-\d{2}-\d{4}\)?)?\s*$", ln)
            if m and not info.turma:
                info.turma = re.sub(r"\s+", " ", m.group(1))
                curso = re.split(r"\s*\(DL|\s+(?:Primeiro|Segundo|Terceiro)\s", m.group(2))[0]
                info.curso = curso.strip(" -")
            m = re.match(r"^\d{5,6}\s*-\s*(Escola\b.+)$", ln, re.I)
            if m:
                info.escola = m.group(1).strip()
            for d, mo, y in re.findall(r"\b(\d{2})-(\d{2})-(\d{4})\b", ln):
                try:
                    dates.append(datetime(int(y), int(mo), int(d)))
                except ValueError:
                    pass
        if not info.emitido:
            for ln in first_page:
                m = re.search(r"Impresso em\s*:\s*(\d{2}-\d{2}-\d{4})", ln)
                if m:
                    info.emitido = m.group(1)
                    break
        if dates:
            info.inicio = min(dates).strftime("%d-%m-%Y")
            info.fim = max(dates).strftime("%d-%m-%Y")
        return info

    @staticmethod
    def _num(token: str) -> int:
        return int(token) if token.isdigit() else 0

    @staticmethod
    def _clean_discipline(name: str) -> str:
        name = re.sub(r"\(\s*Disciplinas\b[^)]*\)?", " ", name, flags=re.I)
        name = re.sub(r"\s+", " ", name).strip(" -–")
        return name

    def _is_structural(self, line: str) -> bool:
        low = line.lower()
        return bool(self.RE_STUDENT.search(line) or self.RE_DATE_START.match(line)
                    or low.startswith("resumo de faltas") or low.startswith("faltas no per")
                    or self.RE_SUMMARY_ROW.match(line))

    def _parse_students(self, lines: List[str]) -> List[StudentRecord]:
        students: List[StudentRecord] = []
        cur: Optional[StudentRecord] = None
        mode = None
        pending: List[str] = []
        last_disc: Optional[str] = None

        i = 0
        while i < len(lines):
            line = lines[i]
            i += 1

            m = self.RE_STUDENT.search(line)
            if m:
                cur = StudentRecord(numero=int(m.group(1)), processo=int(m.group(2)), nome=m.group(3).strip())
                students.append(cur)
                mode, pending, last_disc = None, [], None
                continue
            if cur is None:
                continue

            low = line.lower()
            if low.startswith("faltas no per"):
                mode = "faltas"
                continue
            if low.startswith("resumo de faltas"):
                mode, pending, last_disc = "resumo", [], None
                continue

            if mode == "faltas":
                if not self.RE_DATE_START.match(line):
                    continue
                m = self.RE_ABSENCE.match(line)
                if not m and i < len(lines) and not self._is_structural(lines[i]):
                    m = self.RE_ABSENCE.match(line + " " + lines[i])  # linha partida em duas
                    if m:
                        i += 1
                if m and m.group("estado").lower() == "injustificada":
                    cur.faltas.append(Absence(
                        data=m.group("data"),
                        tempo=re.sub(r"\s+", " ", m.group("tempo")),
                        hora=(m.group("hora") or "").strip(),
                        disciplina=m.group("disc").strip(),
                        tipo=m.group("tipo"),
                    ))
                elif not m:
                    log.info("Linha de falta não reconhecida (%s): %s", cur.processo, line)

            elif mode == "resumo":
                if self.RE_SUMMARY_HEAD.match(line):
                    continue
                m = self.RE_SUMMARY_ROW.match(line)
                if m:
                    # Nomes longos ocupam 2 linhas no PDF, com os números na linha do meio
                    name = self._clean_discipline(" ".join(pending + [m.group("nome")])) or "Outra"
                    pending = []
                    nums = m.group("nums").split()
                    periodo, total = self._num(nums[0]), self._num(nums[1])
                    prev = cur.resumo.get(name, (0, 0))
                    cur.resumo[name] = (prev[0] + periodo, prev[1] + total)
                    last_disc = name
                else:
                    is_suffix = (line.startswith("(") or line[:1].islower()
                                 or line.count(")") > line.count("("))
                    if last_disc is not None and is_suffix:
                        continue  # ex.: «(Disciplinas - oferta de escola)»
                    pending.append(line)

        for st in students:
            st.resumo = {k: v for k, v in st.resumo.items() if v[0] or v[1]}
        return students


# ══════════════════════════════════════════════════════════════════════
#  Limites e níveis de alerta
# ══════════════════════════════════════════════════════════════════════

LEVEL_LABELS = {
    "normal": "Normal",
    "alerta_metade": "Metade do limite",
    "alerta_limite": "Limite atingido",
}


class LimitTable:
    def __init__(self, disciplines: Dict[str, float]):
        self.raw = dict(disciplines)
        self._by_norm = {normalize_discipline(k): v for k, v in disciplines.items()}

    def get(self, discipline: str) -> Optional[float]:
        return self._by_norm.get(normalize_discipline(discipline))


def discipline_status(total: int, limit: Optional[float]) -> Tuple[str, str]:
    if not limit:
        return "none", "Sem limite definido"
    if total > limit:
        return "over", "Limite ultrapassado"
    if total >= limit:
        return "limit", "Limite atingido"
    if total >= limit * 0.5:
        return "half", "Metade do limite"
    return "ok", "Dentro do limite"


def compute_level(record: StudentRecord, limits: LimitTable) -> str:
    """Nível de alerta calculado com o TOTAL ANUAL de faltas injustificadas."""
    level = "normal"
    for disc, (_, total) in record.summary_by_discipline().items():
        key, _ = discipline_status(total, limits.get(disc))
        if key in ("over", "limit"):
            return "alerta_limite"
        if key == "half":
            level = "alerta_metade"
    return level


# ══════════════════════════════════════════════════════════════════════
#  Relatório PDF individual
# ══════════════════════════════════════════════════════════════════════

class ReportGenerator:
    INK = colors.HexColor("#111827")
    MUTED = colors.HexColor("#6B7280")
    ACCENT = colors.HexColor("#1D4ED8")
    LIGHT = colors.HexColor("#F3F4F6")
    RULE = colors.HexColor("#E5E7EB")
    STATUS_COLORS = {
        "ok": ("#DCFCE7", "#166534"),
        "half": ("#FEF3C7", "#92400E"),
        "limit": ("#FEE2E2", "#991B1B"),
        "over": ("#FEE2E2", "#991B1B"),
        "none": (None, "#6B7280"),
    }
    LEVEL_COLORS = {
        "normal": ("#DCFCE7", "#166534"),
        "alerta_metade": ("#FEF3C7", "#92400E"),
        "alerta_limite": ("#FEE2E2", "#991B1B"),
    }
    WIDTH = 17 * cm

    def __init__(self):
        base = dict(fontName="Helvetica", textColor=self.INK, alignment=TA_LEFT)
        self.s_title = ParagraphStyle("title", **{**base, "fontName": "Helvetica-Bold", "fontSize": 18, "leading": 22})
        self.s_sub = ParagraphStyle("sub", **{**base, "fontSize": 9.5, "leading": 12, "textColor": self.MUTED})
        self.s_h2 = ParagraphStyle("h2", **{**base, "fontName": "Helvetica-Bold", "fontSize": 11.5, "leading": 14,
                                            "spaceBefore": 16, "spaceAfter": 7})
        self.s_label = ParagraphStyle("label", **{**base, "fontSize": 7.5, "leading": 9, "textColor": self.MUTED})
        self.s_value = ParagraphStyle("value", **{**base, "fontName": "Helvetica-Bold", "fontSize": 10, "leading": 12})
        self.s_cell = ParagraphStyle("cell", **{**base, "fontSize": 9, "leading": 11})
        self.s_kpi = ParagraphStyle("kpi", **{**base, "fontName": "Helvetica-Bold", "fontSize": 20, "leading": 24})
        self.s_kpi_small = ParagraphStyle("kpis", **{**base, "fontName": "Helvetica-Bold", "fontSize": 13,
                                                     "leading": 24})
        self.s_kpi_label = ParagraphStyle("kpil", **{**base, "fontSize": 8, "leading": 10, "textColor": self.MUTED})
        self.s_note = ParagraphStyle("note", **{**base, "fontSize": 7.5, "leading": 10, "textColor": self.MUTED})
        self.s_muted = ParagraphStyle("muted", **{**base, "fontSize": 9, "leading": 12, "textColor": self.MUTED})
        self.s_info = ParagraphStyle("info", **{**base, "fontSize": 8.5, "leading": 11,
                                                "textColor": colors.HexColor("#1E40AF")})

    @staticmethod
    def _esc(text) -> str:
        return xml_escape(str(text if text is not None else ""))

    def _canvas_class(self, footer_left: str):
        rule, muted = self.RULE, self.MUTED

        class NumberedCanvas(rl_canvas.Canvas):
            def __init__(self, *args, **kwargs):
                super().__init__(*args, **kwargs)
                self._pages = []

            def showPage(self):
                self._pages.append(dict(self.__dict__))
                self._startPage()

            def save(self):
                total = len(self._pages)
                for state in self._pages:
                    self.__dict__.update(state)
                    w, _ = A4
                    self.setStrokeColor(rule)
                    self.setLineWidth(0.6)
                    self.line(2 * cm, 1.55 * cm, w - 2 * cm, 1.55 * cm)
                    self.setFont("Helvetica", 7.5)
                    self.setFillColor(muted)
                    self.drawString(2 * cm, 1.1 * cm, footer_left)
                    self.drawRightString(w - 2 * cm, 1.1 * cm, f"Página {self._pageNumber} de {total}")
                    super().showPage()
                super().save()

        return NumberedCanvas

    def generate(self, output_path: str, student: Dict, record: StudentRecord, info: ExtractInfo,
                 limits: LimitTable, nome_dt: str):
        """student: nome, numero, processo, nome_ee, is_inclusivo, turma_label"""
        esc = self._esc
        level = compute_level(record, limits)
        story = []

        # Cabeçalho
        story.append(Paragraph("Relatório de Faltas Injustificadas", self.s_title))
        if info.escola:
            story.append(Paragraph(esc(info.escola), self.s_sub))
        story.append(HRFlowable(width="100%", thickness=2, color=self.ACCENT, spaceBefore=8, spaceAfter=12))

        # Dados do aluno
        def lab(t):
            return Paragraph(esc(t).upper(), self.s_label)

        def val(t):
            return Paragraph(esc(t) if t else "—", self.s_value)

        numero_proc = " / ".join(str(x) for x in (student.get("numero"), student.get("processo")) if x)
        info_table = Table([
            [lab("Aluno"), val(student.get("nome")), lab("N.º / Processo"), val(numero_proc)],
            [lab("Turma"), val(student.get("turma_label")), lab("Período"), val(info.periodo)],
            [lab("Enc. de Educação"), val(student.get("nome_ee")), lab("Extrato emitido em"), val(info.emitido)],
        ], colWidths=[2.9 * cm, 6.4 * cm, 2.8 * cm, 4.9 * cm])
        info_table.setStyle(TableStyle([
            ("BACKGROUND", (0, 0), (-1, -1), self.LIGHT),
            ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
            ("LEFTPADDING", (0, 0), (-1, -1), 8),
            ("RIGHTPADDING", (0, 0), (-1, -1), 6),
            ("TOPPADDING", (0, 0), (-1, -1), 5),
            ("BOTTOMPADDING", (0, 0), (-1, -1), 5),
        ]))
        story.append(info_table)

        if student.get("is_inclusivo"):
            note = Table([[Paragraph(
                "<b>Educação Inclusiva.</b> Para alunos abrangidos pela Educação Inclusiva, as faltas são "
                "contabilizadas de acordo com o Plano Educativo Individual (PEI) e legislação específica.",
                self.s_info)]], colWidths=[self.WIDTH])
            note.setStyle(TableStyle([
                ("BACKGROUND", (0, 0), (-1, -1), colors.HexColor("#EFF6FF")),
                ("LEFTPADDING", (0, 0), (-1, -1), 10), ("RIGHTPADDING", (0, 0), (-1, -1), 10),
                ("TOPPADDING", (0, 0), (-1, -1), 7), ("BOTTOMPADDING", (0, 0), (-1, -1), 7),
            ]))
            story.append(Spacer(1, 8))
            story.append(note)

        # Indicadores
        lvl_bg, lvl_fg = self.LEVEL_COLORS[level]

        def kpi(value, label, style):
            t = Table([[Paragraph(value, style)], [Paragraph(esc(label), self.s_kpi_label)]],
                      colWidths=[5.3 * cm])
            t.setStyle(TableStyle([("LEFTPADDING", (0, 0), (-1, -1), 0), ("RIGHTPADDING", (0, 0), (-1, -1), 0),
                                   ("TOPPADDING", (0, 0), (-1, -1), 0), ("BOTTOMPADDING", (0, 0), (-1, -1), 1)]))
            return t

        kpis = Table([[
            kpi(str(record.total_periodo), "Faltas injustificadas no período", self.s_kpi), "",
            kpi(str(record.total_anual), "Total anual de faltas injustificadas", self.s_kpi), "",
            kpi(f'<font color="{lvl_fg}">{esc(LEVEL_LABELS[level])}</font>', "Situação global", self.s_kpi_small),
        ]], colWidths=[5.5 * cm, 0.25 * cm, 5.5 * cm, 0.25 * cm, 5.5 * cm])
        kpis.setStyle(TableStyle([
            ("BOX", (0, 0), (0, 0), 0.8, self.RULE),
            ("BOX", (2, 0), (2, 0), 0.8, self.RULE),
            ("BACKGROUND", (4, 0), (4, 0), colors.HexColor(lvl_bg)),
            ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
            ("LEFTPADDING", (0, 0), (-1, -1), 10),
            ("TOPPADDING", (0, 0), (-1, -1), 7),
            ("BOTTOMPADDING", (0, 0), (-1, -1), 8),
        ]))
        story.append(Spacer(1, 12))
        story.append(kpis)

        # Listagem do período
        title = "Faltas injustificadas no período"
        if info.periodo:
            title += f" ({info.periodo})"
        story.append(Paragraph(esc(title), self.s_h2))
        if record.faltas:
            data = [["Data", "Tempo", "Horário", "Disciplina", "Tipo"]]
            for f in record.faltas:
                data.append([f.data, f.tempo, f.hora, Paragraph(esc(f.disciplina), self.s_cell), f.tipo])
            t = Table(data, colWidths=[2.3 * cm, 2.1 * cm, 2.5 * cm, 7.7 * cm, 2.4 * cm], repeatRows=1)
            t.setStyle(TableStyle([
                ("BACKGROUND", (0, 0), (-1, 0), self.LIGHT),
                ("FONTNAME", (0, 0), (-1, 0), "Helvetica-Bold"),
                ("FONTSIZE", (0, 0), (-1, 0), 8),
                ("TEXTCOLOR", (0, 0), (-1, 0), self.MUTED),
                ("FONTNAME", (0, 1), (-1, -1), "Helvetica"),
                ("FONTSIZE", (0, 1), (-1, -1), 9),
                ("TEXTCOLOR", (0, 1), (-1, -1), self.INK),
                ("LINEBELOW", (0, 0), (-1, -1), 0.5, self.RULE),
                ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
                ("TOPPADDING", (0, 0), (-1, -1), 4),
                ("BOTTOMPADDING", (0, 0), (-1, -1), 4),
                ("LEFTPADDING", (0, 0), (-1, -1), 6),
            ]))
            story.append(t)
        else:
            story.append(Paragraph("Não há faltas injustificadas registadas no período do extrato.", self.s_muted))

        # Resumo anual
        story.append(Paragraph("Resumo por disciplina — faltas injustificadas", self.s_h2))
        summary = record.summary_by_discipline()
        rows = [["Disciplina", "No período", "Total anual", "Limite", "Situação"]]
        cmds = [
            ("BACKGROUND", (0, 0), (-1, 0), self.LIGHT),
            ("FONTNAME", (0, 0), (-1, 0), "Helvetica-Bold"),
            ("FONTSIZE", (0, 0), (-1, 0), 8),
            ("TEXTCOLOR", (0, 0), (-1, 0), self.MUTED),
            ("FONTNAME", (0, 1), (-1, -1), "Helvetica"),
            ("FONTSIZE", (0, 1), (-1, -1), 9),
            ("TEXTCOLOR", (0, 1), (-1, -1), self.INK),
            ("ALIGN", (1, 0), (3, -1), "CENTER"),
            ("ALIGN", (4, 0), (4, -1), "CENTER"),
            ("LINEBELOW", (0, 0), (-1, -2), 0.5, self.RULE),
            ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
            ("TOPPADDING", (0, 0), (-1, -1), 4),
            ("BOTTOMPADDING", (0, 0), (-1, -1), 4),
            ("LEFTPADDING", (0, 0), (-1, -1), 6),
        ]
        sum_p = sum_t = 0
        for r, (disc, (p, t)) in enumerate(summary.items(), start=1):
            limit = limits.get(disc)
            key, label = discipline_status(t, limit)
            if key == "none":
                label = "—"
            rows.append([Paragraph(esc(disc), self.s_cell), str(p), str(t), format_limit(limit) or "—", label])
            bg, fg = self.STATUS_COLORS[key]
            if bg:
                cmds.append(("BACKGROUND", (4, r), (4, r), colors.HexColor(bg)))
            cmds.append(("TEXTCOLOR", (4, r), (4, r), colors.HexColor(fg)))
            cmds.append(("FONTNAME", (2, r), (2, r), "Helvetica-Bold"))
            if key in ("limit", "over"):
                cmds.append(("TEXTCOLOR", (2, r), (2, r), colors.HexColor(fg)))
            sum_p += p
            sum_t += t
        rows.append(["Total", str(sum_p), str(sum_t), "", ""])
        cmds += [
            ("FONTNAME", (0, -1), (-1, -1), "Helvetica-Bold"),
            ("LINEABOVE", (0, -1), (-1, -1), 0.9, self.INK),
        ]
        t = Table(rows, colWidths=[7.4 * cm, 2.2 * cm, 2.4 * cm, 1.8 * cm, 3.2 * cm], repeatRows=1)
        t.setStyle(TableStyle(cmds))
        story.append(t)

        ate = f"segundo o extrato emitido em {info.emitido}" if info.emitido else "até à data do extrato"
        closing = [Spacer(1, 6), Paragraph(
            f"<b>No período</b>: faltas injustificadas no período do extrato. "
            f"<b>Total anual</b>: faltas injustificadas acumuladas desde o início do ano letivo, {esc(ate)}. "
            f"<b>Limite</b>: número máximo de faltas injustificadas por disciplina no ano letivo.",
            self.s_note),
            Spacer(1, 18),
            Paragraph("O(A) Diretor(a) de Turma", self.s_muted),
            Spacer(1, 2),
            Paragraph(esc(nome_dt), self.s_value)]
        story.append(KeepTogether(closing))

        footer = f"Relatório gerado em {datetime.now().strftime('%d/%m/%Y às %H:%M')}"
        if info.escola:
            footer = f"{info.escola}  ·  {footer}"
        doc = SimpleDocTemplate(
            output_path, pagesize=A4,
            leftMargin=2 * cm, rightMargin=2 * cm, topMargin=1.7 * cm, bottomMargin=2.2 * cm,
            title=f"Relatório de Faltas — {student.get('nome', '')}", author=nome_dt,
            subject="Faltas injustificadas", creator=f"{APP_NAME} {APP_VERSION}",
        )
        doc.build(story, canvasmaker=self._canvas_class(footer))


# ══════════════════════════════════════════════════════════════════════
#  Email
# ══════════════════════════════════════════════════════════════════════

SMTP_PRESETS = {
    "Outlook / Hotmail": ("smtp-mail.outlook.com", 587),
    "Microsoft 365": ("smtp.office365.com", 587),
    "Gmail": ("smtp.gmail.com", 587),
    "Outro servidor": ("", 587),
}
DEFAULT_PRESET = "Outlook / Hotmail"


def make_ssl_context() -> ssl.SSLContext:
    ctx = ssl.create_default_context()
    try:
        import certifi
        ctx.load_verify_locations(cafile=certifi.where())
    except Exception:
        pass
    return ctx


def friendly_smtp_error(exc: Exception) -> str:
    if isinstance(exc, smtplib.SMTPAuthenticationError):
        detail = exc.smtp_error.decode("utf-8", "ignore") if isinstance(exc.smtp_error, bytes) else str(exc.smtp_error)
        return ("Autenticação recusada pelo servidor. Verifique o email e a password "
                "(em Gmail/Microsoft pode ser necessária uma «palavra-passe de aplicação»)."
                f"\nResposta do servidor: {detail.strip()[:200]}")
    if isinstance(exc, (socket.gaierror, ConnectionRefusedError)):
        return "Não foi possível contactar o servidor. Verifique a ligação à internet e o servidor SMTP."
    if isinstance(exc, (socket.timeout, TimeoutError)):
        return "O servidor não respondeu a tempo."
    if isinstance(exc, ssl.SSLError):
        return f"Erro na ligação segura (SSL): {exc}"
    if isinstance(exc, smtplib.SMTPRecipientsRefused):
        return "O endereço de destino foi recusado pelo servidor."
    return str(exc) or exc.__class__.__name__


class EmailSender:
    """Ligação SMTP reutilizada para enviar vários emails."""

    def __init__(self, host: str, port: int, user: str, password: str, from_name: str = "",
                 bcc_self: bool = False):
        self.host, self.port = host, int(port or 587)
        self.user, self.password = user, password
        self.from_name, self.bcc_self = from_name, bcc_self
        self.server: Optional[smtplib.SMTP] = None

    def connect(self):
        ctx = make_ssl_context()
        if self.port == 465:
            server = smtplib.SMTP_SSL(self.host, self.port, timeout=30, context=ctx)
        else:
            server = smtplib.SMTP(self.host, self.port, timeout=30)
            server.ehlo()
            server.starttls(context=ctx)
            server.ehlo()
        server.login(self.user, self.password)
        self.server = server

    def close(self):
        if self.server is not None:
            try:
                self.server.quit()
            except Exception:
                pass
            self.server = None

    def send(self, to: List[str], subject: str, body: str, attachment: Optional[str] = None):
        msg = EmailMessage()
        msg["From"] = formataddr((self.from_name, self.user)) if self.from_name else self.user
        msg["To"] = ", ".join(to)
        msg["Subject"] = subject
        msg["Date"] = formatdate(localtime=True)
        msg["Message-ID"] = make_msgid(domain=self.user.split("@")[-1] or None)
        msg.set_content(body)
        if attachment and os.path.exists(attachment):
            with open(attachment, "rb") as fh:
                msg.add_attachment(fh.read(), maintype="application", subtype="pdf",
                                   filename=os.path.basename(attachment))
        recipients = list(to) + ([self.user] if self.bcc_self else [])
        if self.server is None:
            self.connect()
        try:
            self.server.send_message(msg, from_addr=self.user, to_addrs=recipients)
        except smtplib.SMTPServerDisconnected:
            self.server = None
            self.connect()
            self.server.send_message(msg, from_addr=self.user, to_addrs=recipients)


# ══════════════════════════════════════════════════════════════════════
#  Interface — estilo
# ══════════════════════════════════════════════════════════════════════

C_BG = ("#F4F6F9", "#141619")
C_SIDEBAR = ("#FFFFFF", "#1A1D22")
C_CARD = ("#FFFFFF", "#1E2127")
C_BORDER = ("#E3E7ED", "#2C3139")
C_HEAD = ("#F8FAFC", "#23272E")
C_TEXT = ("#101828", "#E7E9ED")
C_MUTED = ("#667085", "#99A1AE")
C_ACCENT = ("#2563EB", "#3B82F6")
C_ACCENT_HOVER = ("#1D4ED8", "#2563EB")
C_SUBTLE_HOVER = ("#EEF2F7", "#2A2F37")
C_SUCCESS = ("#15803D", "#4ADE80")
C_WARN = ("#B45309", "#FBBF24")
C_DANGER = ("#DC2626", "#F87171")
C_INPUT = ("#FFFFFF", "#23272E")

LEVEL_PILLS = {
    "normal": (("#E7F6EC", "#15301F"), ("#18794E", "#6EE7A8")),
    "alerta_metade": (("#FEF3E2", "#3A2C0C"), ("#A35A00", "#FBBF5A")),
    "alerta_limite": (("#FDECEC", "#3D1719"), ("#B42318", "#FCA5A5")),
}
PILL_EI = (("#E8F0FE", "#1A2B4A"), ("#1E4FD8", "#93B4FD"))
PILL_NEUTRAL = (("#F1F3F6", "#2A2F37"), ("#475467", "#C0C6D0"))

APPEARANCE = {"Automático": "System", "Claro": "Light", "Escuro": "Dark"}

_FONT_CACHE: Dict[Tuple[int, str], ctk.CTkFont] = {}


def F(size: int = 13, weight: str = "normal") -> ctk.CTkFont:
    key = (size, weight)
    if key not in _FONT_CACHE:
        _FONT_CACHE[key] = ctk.CTkFont(size=size, weight=weight)
    return _FONT_CACHE[key]


def _merge(defaults: Dict, overrides: Dict) -> Dict:
    out = dict(defaults)
    out.update(overrides)
    return out


def btn_primary(master, text, command=None, **kw) -> ctk.CTkButton:
    return ctk.CTkButton(master, **_merge(dict(
        text=text, command=command, fg_color=C_ACCENT, hover_color=C_ACCENT_HOVER, text_color="#FFFFFF",
        text_color_disabled=("#DDE6FB", "#6B7A99"), corner_radius=8, height=34, font=F(13, "bold")), kw))


def btn_secondary(master, text, command=None, **kw) -> ctk.CTkButton:
    return ctk.CTkButton(master, **_merge(dict(
        text=text, command=command, fg_color="transparent", hover_color=C_SUBTLE_HOVER, text_color=C_TEXT,
        text_color_disabled=C_MUTED, border_width=1, border_color=C_BORDER, corner_radius=8, height=34,
        font=F(13)), kw))


def btn_ghost(master, text, command=None, **kw) -> ctk.CTkButton:
    return ctk.CTkButton(master, **_merge(dict(
        text=text, command=command, fg_color="transparent", hover_color=C_SUBTLE_HOVER, text_color=C_TEXT,
        corner_radius=8, height=34, anchor="w", font=F(13)), kw))


def text_width(text: str, size: int = 13, weight: str = "normal", padding: int = 28) -> int:
    return F(size, weight).measure(text) + padding


def pill(master, text: str, palette, width: int = 0, size: int = 11, height: int = 24) -> ctk.CTkLabel:
    bg, fg = palette
    return ctk.CTkLabel(master, text=text, fg_color=bg, text_color=fg, corner_radius=height // 2 - 2,
                        height=height, width=width or max(34, text_width(text, size, "bold", 20)),
                        font=F(size, "bold"))


def entry(master, **kw) -> ctk.CTkEntry:
    return ctk.CTkEntry(master, **_merge(dict(height=34, corner_radius=8, border_width=1, border_color=C_BORDER,
                                              fg_color=C_INPUT, text_color=C_TEXT, font=F(13)), kw))


def field_label(master, text: str) -> ctk.CTkLabel:
    return ctk.CTkLabel(master, text=text, font=F(12, "bold"), text_color=C_MUTED, anchor="w", height=20)


def window_scaling(widget) -> float:
    try:
        return ctk.ScalingTracker.get_window_scaling(widget) or 1.0
    except Exception:
        return 1.0


def screen_size_logical(widget) -> Tuple[int, int]:
    """Tamanho do ecrã nas unidades usadas pelo CustomTkinter em geometry()/minsize().
    No Windows com escala a 125%/150% o ecrã é medido em píxeis físicos."""
    s = window_scaling(widget)
    return int(widget.winfo_screenwidth() / s), int(widget.winfo_screenheight() / s)


def set_windows_icon(window):
    if IS_WIN:
        ico = resource_path(os.path.join("assets", "icon.ico"))
        if os.path.exists(ico):
            try:
                window.iconbitmap(ico)
            except tk.TclError:
                pass


class BaseDialog(ctk.CTkToplevel):
    """Janela de diálogo modal, centrada na janela principal."""

    def __init__(self, master, title: str, width: int, height: int, modal: bool = True):
        super().__init__(master)
        self.withdraw()
        self.title(title)
        self.configure(fg_color=C_BG)
        set_windows_icon(self)
        root = master.winfo_toplevel()
        self.transient(root)
        root.update_idletasks()
        # Tamanhos em unidades lógicas (o CustomTkinter aplica a escala); posições em píxeis físicos
        s = window_scaling(self)
        sw, sh = screen_size_logical(self)
        width, height = min(width, sw - 40), min(height, sh - 90)
        self.minsize(min(width, 420), min(height, 300))
        x = root.winfo_rootx() + max(0, int((root.winfo_width() - width * s) // 2))
        y = root.winfo_rooty() + max(0, int((root.winfo_height() - height * s) // 3))
        x = max(0, min(x, int(self.winfo_screenwidth() - width * s)))
        y = max(0, min(y, int(self.winfo_screenheight() - (height + 60) * s)))
        self.geometry(f"{width}x{height}+{x}+{y}")
        self.protocol("WM_DELETE_WINDOW", self.close)
        self.bind("<Escape>", lambda e: self.close())
        self._modal = modal
        self.after(20, self._reveal)

    def _reveal(self):
        self.deiconify()
        self.lift()
        self.focus_force()
        if self._modal:
            self.after(80, self._grab)

    def _grab(self):
        try:
            self.grab_set()
        except tk.TclError:
            self.after(100, self._grab)

    def close(self):
        try:
            self.grab_release()
        except tk.TclError:
            pass
        parent = self.master
        self.destroy()
        if isinstance(parent, BaseDialog) and parent._modal and parent.winfo_exists():
            parent.after(60, parent._grab)

    def footer(self) -> ctk.CTkFrame:
        bar = ctk.CTkFrame(self, fg_color="transparent")
        bar.pack(side="bottom", fill="x", padx=22, pady=(8, 18))
        return bar


# ══════════════════════════════════════════════════════════════════════
#  Dados da sessão
# ══════════════════════════════════════════════════════════════════════

@dataclass
class ReportItem:
    processo: int
    numero: int
    nome: str
    nome_ee: str
    email: str
    is_inclusivo: bool
    in_db: bool
    record: StudentRecord
    level: str
    pdf_path: str
    status: str = ""  # "", "sending", "sent", "failed"


# ══════════════════════════════════════════════════════════════════════
#  Tabela de resultados (janela principal)
# ══════════════════════════════════════════════════════════════════════

class ResultsTable(ctk.CTkFrame):
    # (título, largura fixa ou None = flexível, alinhamento)
    COLUMNS = [
        ("", 40, "center"),
        ("Nº", 36, "center"),
        ("Aluno", None, "w"),
        ("Período", 64, "center"),
        ("Total ano", 74, "center"),
        ("Situação", 132, "center"),
        ("Email do EE", None, "w"),
        ("", 170, "e"),
    ]
    NAME_COL, EMAIL_COL = 2, 6
    CELL_PAD = 6
    STATUS = {
        "sending": ("A enviar…", PILL_EI),
        "sent": ("Enviado ✓", LEVEL_PILLS["normal"]),
        "failed": ("Falhou", LEVEL_PILLS["alerta_limite"]),
        "edited": ("Editado", PILL_NEUTRAL),
    }

    def __init__(self, master, app: "MainApp"):
        super().__init__(master, fg_color=C_CARD, corner_radius=12, border_width=1, border_color=C_BORDER)
        self.app = app
        self.rows: Dict[int, Dict] = {}
        self._name_w, self._email_w = 220, 190
        self._layout_job = None
        self.body = ctk.CTkScrollableFrame(self, fg_color=C_CARD, corner_radius=0,
                                           scrollbar_button_color=C_BORDER)
        self.body.pack(fill="both", expand=True, padx=4, pady=4)
        for i, (_, width, _) in enumerate(self.COLUMNS):
            self.body.grid_columnconfigure(i, minsize=width or 0, weight=0)
        self._fixed = sum(w for _, w, _ in self.COLUMNS if w) + 4 * self.CELL_PAD + 12
        self._build_header()
        try:
            self.body._parent_canvas.bind("<Configure>", self._schedule_layout, add="+")
        except AttributeError:
            self.bind("<Configure>", self._schedule_layout, add="+")

    def _build_header(self):
        for i, (title, _, anchor) in enumerate(self.COLUMNS):
            if title:
                ctk.CTkLabel(self.body, text=title.upper(), font=F(11, "bold"), text_color=C_MUTED,
                             anchor=anchor, height=30).grid(row=0, column=i, sticky="w" if anchor == "w" else "",
                                                            padx=self.CELL_PAD, pady=(4, 2))
        self.master_var = tk.BooleanVar(value=False)
        self.master_cb = ctk.CTkCheckBox(self.body, text="", width=22, checkbox_width=18, checkbox_height=18,
                                         corner_radius=5, border_width=2, variable=self.master_var,
                                         command=self._on_master)
        self.master_cb.grid(row=0, column=0, pady=(4, 2))
        ctk.CTkFrame(self.body, height=1, fg_color=C_BORDER, corner_radius=0).grid(
            row=1, column=0, columnspan=len(self.COLUMNS), sticky="ew")

    # ── Largura das colunas flexíveis ──
    def _scaling(self) -> float:
        try:
            return ctk.ScalingTracker.get_widget_scaling(self)
        except Exception:
            return 1.0

    def _schedule_layout(self, _event=None):
        if self._layout_job:
            self.after_cancel(self._layout_job)
        self._layout_job = self.after(60, self._layout)

    def _layout(self):
        self._layout_job = None
        s = self._scaling()
        try:
            total = self.body._parent_canvas.winfo_width() / s
        except AttributeError:
            total = self.winfo_width() / s - 24
        if total < 50:
            return
        avail = max(300, total - self._fixed)
        self._name_w = int(avail * 0.55)
        self._email_w = int(avail - self._name_w)
        self.body.grid_columnconfigure(self.NAME_COL, minsize=int(self._name_w * s))
        self.body.grid_columnconfigure(self.EMAIL_COL, minsize=int(self._email_w * s))
        for p in self.rows:
            self._fit_texts(p)

    @staticmethod
    def _elide_px(text: str, font: ctk.CTkFont, max_px: float) -> str:
        if font.measure(text) <= max_px:
            return text
        lo, hi = 0, len(text)
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if font.measure(text[:mid].rstrip() + "…") <= max_px:
                lo = mid
            else:
                hi = mid - 1
        return text[:lo].rstrip() + "…"

    def _fit_texts(self, processo: int):
        row = self.rows[processo]
        s = self._scaling()
        pills = sum(w.winfo_reqwidth() / s + 8 for w in row["pills"] if w.winfo_manager())
        row["name"].configure(text=self._elide_px(row["item"].nome, F(13, "bold"), self._name_w - pills - 4))
        row["email"].configure(text=self._elide_px(row["email_text"], F(12), self._email_w - 4))

    def clear(self):
        for row in self.rows.values():
            for w in row["widgets"]:
                w.destroy()
        self.rows = {}

    def populate(self, items: List[ReportItem], selected: Dict[int, bool]):
        self.clear()
        for idx, item in enumerate(items):
            self._add_row(idx, item, selected.get(item.processo))
        try:
            self.body._parent_canvas.yview_moveto(0)
        except Exception:
            pass
        self._sync_master()
        self._schedule_layout()

    def _add_row(self, idx: int, item: ReportItem, checked: Optional[bool]):
        r = 2 + idx * 2
        b = self.body
        pad = self.CELL_PAD
        widgets = []

        var = tk.BooleanVar(value=False)
        cb = ctk.CTkCheckBox(b, text="", width=22, checkbox_width=18, checkbox_height=18, corner_radius=5,
                             border_width=2, variable=var, command=self._on_check)
        cb.grid(row=r, column=0, pady=9)
        widgets.append(cb)

        num = ctk.CTkLabel(b, text=str(item.numero or "—"), font=F(13), text_color=C_MUTED)
        num.grid(row=r, column=1)
        widgets.append(num)

        name_cell = ctk.CTkFrame(b, fg_color="transparent")
        name_cell.grid(row=r, column=2, sticky="w", padx=pad)
        name = ctk.CTkLabel(name_cell, text=item.nome, font=F(13, "bold"), text_color=C_TEXT, anchor="w")
        name.pack(side="left")
        pills = []
        if item.is_inclusivo:
            ei = pill(name_cell, "EI", PILL_EI)
            ei.pack(side="left", padx=(8, 0))
            pills.append(ei)
        status = pill(name_cell, "Enviado ✓", LEVEL_PILLS["normal"])
        pills.append(status)
        widgets.append(name_cell)

        p = item.record.total_periodo
        per = ctk.CTkLabel(b, text=str(p), font=F(14, "bold" if p else "normal"),
                           text_color=C_TEXT if p else C_MUTED)
        per.grid(row=r, column=3)
        widgets.append(per)

        ano = ctk.CTkLabel(b, text=str(item.record.total_anual), font=F(14, "bold"), text_color=C_TEXT)
        ano.grid(row=r, column=4)
        widgets.append(ano)

        lvl = pill(b, LEVEL_LABELS[item.level], LEVEL_PILLS[item.level], width=124)
        lvl.grid(row=r, column=5)
        widgets.append(lvl)

        email = ctk.CTkLabel(b, text="", font=F(12), anchor="w")
        email.grid(row=r, column=6, sticky="w", padx=pad)
        widgets.append(email)

        actions = ctk.CTkFrame(b, fg_color="transparent")
        actions.grid(row=r, column=7, sticky="e", padx=(0, pad))
        small = dict(height=28, font=F(12), corner_radius=7)
        btn_secondary(actions, "Ver", lambda p=item.processo: self.app.view_report(p), width=42, **small
                      ).pack(side="left", padx=2)
        btn_secondary(actions, "Editar", lambda p=item.processo: self.app.edit_message(p), width=54, **small
                      ).pack(side="left", padx=2)
        send_btn = btn_primary(actions, "Enviar", lambda p=item.processo: self.app.send_single(p), width=58,
                               height=28, font=F(12, "bold"), corner_radius=7)
        send_btn.pack(side="left", padx=2)
        widgets.append(actions)

        sep = ctk.CTkFrame(b, height=1, fg_color=C_BORDER, corner_radius=0)
        sep.grid(row=r + 1, column=0, columnspan=len(self.COLUMNS), sticky="ew")
        widgets.append(sep)

        row = dict(item=item, var=var, cb=cb, name=name, email=email, email_text="", status=status,
                   pills=pills, send_btn=send_btn, widgets=widgets, visible=True)
        self.rows[item.processo] = row
        for w in (num, name, name_cell):
            w.bind("<Button-1>", lambda e, p=item.processo: self._toggle(p))
        self.refresh_row(item.processo)
        if checked is None:
            checked = bool(item.record.faltas) and self._can_send(item.processo)
        var.set(bool(checked) and self._can_send(item.processo))

    # ── Estado das linhas ──
    def _target_email(self, processo: int) -> str:
        custom = self.app.custom_messages.get(processo)
        return custom["to"] if custom else self.rows[processo]["item"].email

    def _can_send(self, processo: int) -> bool:
        return emails_valid(self._target_email(processo))

    def refresh_row(self, processo: int):
        row = self.rows.get(processo)
        if not row:
            return
        item: ReportItem = row["item"]
        target = self._target_email(processo)
        if not item.in_db and processo not in self.app.custom_messages:
            row["email_text"], color = "Não está na lista de alunos", C_WARN
        elif not target.strip():
            row["email_text"], color = "Sem email", C_DANGER
        elif not emails_valid(target):
            row["email_text"], color = f"Inválido: {target}", C_DANGER
        else:
            row["email_text"], color = target, C_MUTED
        row["email"].configure(text_color=color)

        can = self._can_send(processo)
        row["cb"].configure(state="normal" if can else "disabled")
        row["send_btn"].configure(state="normal" if can else "disabled")
        if not can:
            row["var"].set(False)

        key = item.status or ("edited" if processo in self.app.custom_messages else "")
        status = row["status"]
        if key:
            text, (bg, fg) = self.STATUS[key]
            status.configure(text=text, fg_color=bg, text_color=fg,
                             width=max(34, text_width(text, 11, "bold", 20)))
            if not status.winfo_manager():
                status.pack(side="left", padx=(8, 0))
        elif status.winfo_manager():
            status.pack_forget()
        self._fit_texts(processo)

    def _toggle(self, processo: int):
        row = self.rows.get(processo)
        if row and self._can_send(processo):
            row["var"].set(not row["var"].get())
            self._on_check()

    def _on_check(self):
        self._sync_master()
        self.app.on_selection_changed()

    def _sync_master(self):
        visible = [r for p, r in self.rows.items() if r["visible"] and self._can_send(p)]
        self.master_var.set(bool(visible) and all(r["var"].get() for r in visible))

    def _on_master(self):
        value = self.master_var.get()
        for p, r in self.rows.items():
            if r["visible"] and self._can_send(p):
                r["var"].set(value)
        self.app.on_selection_changed()

    def select_where(self, predicate: Callable[[ReportItem], bool]):
        for p, r in self.rows.items():
            r["var"].set(self._can_send(p) and r["visible"] and predicate(r["item"]))
        self._on_check()

    def selected(self) -> List[int]:
        return [p for p, r in self.rows.items() if r["var"].get() and self._can_send(p)]

    def selection_state(self) -> Dict[int, bool]:
        return {p: r["var"].get() for p, r in self.rows.items()}

    def filter(self, text: str):
        needle = strip_accents(text or "").lower().strip()
        for r in self.rows.values():
            item = r["item"]
            hay = strip_accents(f"{item.numero} {item.nome}").lower()
            show = not needle or needle in hay
            if show != r["visible"]:
                r["visible"] = show
                for w in r["widgets"]:
                    if show:
                        w.grid()
                    else:
                        w.grid_remove()
        self._sync_master()


# ══════════════════════════════════════════════════════════════════════
#  Janela principal
# ══════════════════════════════════════════════════════════════════════

class MainApp(ctk.CTk):
    def __init__(self):
        self.db = DatabaseManager()
        ctk.set_appearance_mode(self.db.get_config("appearance", "System"))
        ctk.set_default_color_theme("blue")
        super().__init__(fg_color=C_BG)

        self.title(APP_NAME)
        s = window_scaling(self)
        sw, sh = screen_size_logical(self)
        w, h = min(1400, sw - 40), min(880, sh - 88)
        x = max(0, int((self.winfo_screenwidth() - w * s) // 2))
        y = max(0, int((self.winfo_screenheight() - (h + 40) * s) // 3))
        self.geometry(f"{w}x{h}+{x}+{y}")
        self.minsize(min(1200, w), min(600, h))
        set_windows_icon(self)

        if not self.db.get_config("nome_dt"):
            self.db.set_config("nome_dt", "Diretor(a) de Turma")

        self.parser = PDFParser()
        self.reporter = ReportGenerator()
        self.session_dir = tempfile.mkdtemp(prefix="RelatoriosFaltas_")
        atexit.register(shutil.rmtree, self.session_dir, True)

        self.pdf_path: Optional[str] = None
        self.parsed: Optional[ParsedExtract] = None
        self.items: Dict[int, ReportItem] = {}
        self.custom_messages: Dict[int, Dict[str, str]] = {}
        self.session_password: Optional[str] = None
        self.busy = False
        self.sending = False
        self._ui_queue: "queue.Queue[Tuple[Callable, tuple]]" = queue.Queue()

        self._build_ui()
        self._build_menu()
        self._bind_shortcuts()
        self.protocol("WM_DELETE_WINDOW", self.on_close)
        self.report_callback_exception = self._on_tk_error
        self.after(40, self._poll_queue)
        self.refresh_sidebar()
        self._show_view("empty")

        for arg in sys.argv[1:]:
            if arg.lower().endswith(".pdf") and os.path.exists(arg):
                self.after(300, lambda a=arg: self.load_pdf(a))
                break

    # ── Infraestrutura ──
    def run_in_ui(self, fn: Callable, *args):
        """Agenda uma função para correr na thread da interface (o Tk não é thread-safe)."""
        self._ui_queue.put((fn, args))

    def _poll_queue(self):
        try:
            while True:
                fn, args = self._ui_queue.get_nowait()
                try:
                    fn(*args)
                except Exception:
                    log.exception("Erro num callback da interface")
        except queue.Empty:
            pass
        self.after(40, self._poll_queue)

    def _on_tk_error(self, exc, value, tb):
        log.error("Erro não tratado", exc_info=(exc, value, tb))
        messagebox.showerror(APP_NAME, f"Ocorreu um erro inesperado:\n\n{value}\n\nDetalhes em:\n{LOG_PATH}",
                             parent=self)

    def _build_menu(self):
        if not IS_MAC:
            return
        menubar = tk.Menu(self)
        m_file = tk.Menu(menubar, tearoff=0)
        m_file.add_command(label="Abrir extrato de faltas (PDF)…", accelerator="Command-O", command=self.choose_pdf)
        m_file.add_command(label="Importar lista de alunos (Excel)…", accelerator="Command-I",
                           command=self.import_students)
        m_file.add_separator()
        m_file.add_command(label="Guardar relatórios PDF…", accelerator="Command-S", command=self.export_reports)
        menubar.add_cascade(label="Ficheiro", menu=m_file)
        m_manage = tk.Menu(menubar, tearoff=0)
        m_manage.add_command(label="Alunos…", command=self.open_students)
        m_manage.add_command(label="Disciplinas e limites…", command=self.open_disciplines)
        m_manage.add_command(label="Mensagens de email…", command=self.open_templates)
        menubar.add_cascade(label="Gerir", menu=m_manage)
        m_window = tk.Menu(menubar, name="window")
        menubar.add_cascade(label="Janela", menu=m_window)
        m_help = tk.Menu(menubar, name="help", tearoff=0)
        m_help.add_command(label=f"Como usar {APP_NAME}", command=self.show_about)
        menubar.add_cascade(label="Ajuda", menu=m_help)
        tk.Tk.configure(self, menu=menubar)

        self.createcommand("tkAboutDialog", self.show_about)
        self.createcommand("tk::mac::ShowPreferences", self.open_settings)
        self.createcommand("tk::mac::Quit", self.on_close)
        self.createcommand("::tk::mac::OpenDocument", self._on_open_documents)

    def _bind_shortcuts(self):
        self.bind(f"<{MOD_KEY}-o>", lambda e: self.choose_pdf())
        self.bind(f"<{MOD_KEY}-i>", lambda e: self.import_students())
        self.bind(f"<{MOD_KEY}-s>", lambda e: self.export_reports())
        self.bind(f"<{MOD_KEY}-f>", lambda e: self.search.focus_set())
        if not IS_MAC:
            self.bind("<Control-comma>", lambda e: self.open_settings())

    def _on_open_documents(self, *paths):
        for path in paths:
            if path.lower().endswith(".pdf"):
                self.load_pdf(path)
                return
            if path.lower().endswith(".xlsx"):
                self.import_students(path)
                return

    # ── Construção da interface ──
    def _build_ui(self):
        self.grid_columnconfigure(2, weight=1)
        self.grid_rowconfigure(0, weight=1)
        self._build_sidebar()
        ctk.CTkFrame(self, width=1, fg_color=C_BORDER, corner_radius=0).grid(row=0, column=1, sticky="ns")

        main = ctk.CTkFrame(self, fg_color="transparent")
        main.grid(row=0, column=2, sticky="nsew", padx=26, pady=(22, 14))
        main.grid_columnconfigure(0, weight=1)
        main.grid_rowconfigure(2, weight=1)
        self.main = main

        # Cabeçalho
        header = ctk.CTkFrame(main, fg_color="transparent")
        header.grid(row=0, column=0, sticky="ew")
        header.grid_columnconfigure(0, weight=1)
        ctk.CTkLabel(header, text="Alunos com faltas injustificadas", font=F(24, "bold"),
                     text_color=C_TEXT, anchor="w").grid(row=0, column=0, sticky="w")
        self.subtitle = ctk.CTkLabel(header, text="", font=F(13), text_color=C_MUTED, anchor="w")
        self.subtitle.grid(row=1, column=0, sticky="w", pady=(2, 0))
        self.kpi_frame = ctk.CTkFrame(header, fg_color="transparent")
        self.kpi_frame.grid(row=2, column=0, sticky="w", pady=(10, 0))

        # Barra de ferramentas
        bar = ctk.CTkFrame(main, fg_color="transparent")
        bar.grid(row=1, column=0, sticky="ew", pady=(16, 12))
        bar.grid_columnconfigure(2, weight=1)
        self.search = entry(bar, placeholder_text="Pesquisar aluno…", width=200)
        self.search.grid(row=0, column=0, sticky="w")
        self.search.bind("<KeyRelease>", lambda e: self.table.filter(self.search.get()))

        self._selectors = {
            "Todos": lambda it: True,
            "Nenhum": lambda it: False,
            "Com faltas no período": lambda it: bool(it.record.faltas),
            "Em alerta (metade ou limite)": lambda it: it.level != "normal",
            "Limite atingido": lambda it: it.level == "alerta_limite",
        }
        self.select_menu = ctk.CTkOptionMenu(
            bar, values=list(self._selectors), command=self._on_select_menu, width=150, height=34,
            corner_radius=8, font=F(13), dropdown_font=F(13), fg_color=C_CARD, button_color=C_CARD,
            button_hover_color=C_SUBTLE_HOVER, text_color=C_TEXT, dropdown_fg_color=C_CARD,
            dropdown_text_color=C_TEXT, dropdown_hover_color=C_SUBTLE_HOVER, dynamic_resizing=False)
        self.select_menu.set("Selecionar…")
        self.select_menu.grid(row=0, column=1, sticky="w", padx=(10, 0))

        self.export_btn = btn_secondary(bar, "Guardar PDFs…", self.export_reports, width=128)
        self.export_btn.grid(row=0, column=3, padx=(8, 8))
        self.send_btn = btn_primary(bar, "Enviar selecionados", self.send_selected, width=190)
        self.send_btn.grid(row=0, column=4)

        # Área de conteúdo: vazio / a processar / tabela
        self.table = ResultsTable(main, self)
        self.empty_view = self._build_empty_view(main)
        self.busy_view = self._build_busy_view(main)

        self.status = ctk.CTkLabel(main, text="", font=F(12), text_color=C_MUTED, anchor="w")
        self.status.grid(row=3, column=0, sticky="ew", pady=(10, 0))

    def _build_sidebar(self):
        sb = ctk.CTkFrame(self, width=256, corner_radius=0, fg_color=C_SIDEBAR)
        sb.grid(row=0, column=0, sticky="nsw")
        sb.grid_propagate(False)
        sb.pack_propagate(False)

        brand = ctk.CTkFrame(sb, fg_color="transparent")
        brand.pack(fill="x", padx=20, pady=(16, 14))
        ctk.CTkLabel(brand, text="RF", width=40, height=40, corner_radius=11, fg_color=C_ACCENT,
                     text_color="#FFFFFF", font=F(15, "bold")).pack(side="left")
        titles = ctk.CTkFrame(brand, fg_color="transparent")
        titles.pack(side="left", padx=(12, 0))
        ctk.CTkLabel(titles, text=APP_NAME, font=F(16, "bold"), text_color=C_TEXT, anchor="w",
                     height=20).pack(anchor="w")
        ctk.CTkLabel(titles, text=f"Direção de Turma · v{APP_VERSION}", font=F(12), text_color=C_MUTED,
                     anchor="w", height=18).pack(anchor="w")

        # Passo 1
        card1, self.step1_badge, self.step1_value, self.step1_sub, body1 = self._step_card(sb, "1", "Lista de alunos")
        btn_secondary(body1, "Importar Excel…", self.import_students, height=32).pack(fill="x", pady=(8, 0))

        # Passo 2
        card2, self.step2_badge, self.step2_value, self.step2_sub, body2 = self._step_card(
            sb, "2", "Extrato de faltas (PDF)")
        btn_primary(body2, "Escolher PDF…", self.choose_pdf, height=32).pack(fill="x", pady=(8, 0))
        self.reprocess_btn = btn_ghost(body2, "↻  Voltar a processar", self.reprocess, height=28, font=F(12),
                                       text_color=C_MUTED, anchor="center")

        # Gestão
        spacer = ctk.CTkFrame(sb, fg_color="transparent", height=1)
        spacer.pack(fill="both", expand=True)
        ctk.CTkLabel(sb, text="GERIR", font=F(11, "bold"), text_color=C_MUTED, anchor="w").pack(
            fill="x", padx=24, pady=(0, 4))
        for label, cmd in (("Alunos", self.open_students),
                           ("Disciplinas e limites", self.open_disciplines),
                           ("Mensagens de email", self.open_templates),
                           ("Configurações", self.open_settings),
                           ("Sobre e ajuda", self.show_about)):
            btn_ghost(sb, label, cmd, height=32).pack(fill="x", padx=12)
        ctk.CTkFrame(sb, fg_color="transparent", height=8).pack()

    def _step_card(self, parent, number: str, title: str):
        card = ctk.CTkFrame(parent, fg_color=C_BG, corner_radius=12)
        card.pack(fill="x", padx=16, pady=(0, 12))
        top = ctk.CTkFrame(card, fg_color="transparent")
        top.pack(fill="x", padx=14, pady=(10, 0))
        badge = ctk.CTkLabel(top, text=number, width=24, height=24, corner_radius=12, fg_color=C_ACCENT,
                             text_color="#FFFFFF", font=F(12, "bold"))
        badge.pack(side="left")
        ctk.CTkLabel(top, text=title, font=F(13, "bold"), text_color=C_TEXT).pack(side="left", padx=(10, 0))
        body = ctk.CTkFrame(card, fg_color="transparent")
        body.pack(fill="x", padx=14, pady=(4, 12))
        value = ctk.CTkLabel(body, text="", font=F(13), text_color=C_TEXT, anchor="w", justify="left",
                             wraplength=190, height=20)
        value.pack(fill="x")
        sub = ctk.CTkLabel(body, text="", font=F(12), text_color=C_MUTED, anchor="w", justify="left",
                           wraplength=190, height=18)
        sub.pack(fill="x")
        return card, badge, value, sub, body

    def _build_empty_view(self, parent) -> ctk.CTkFrame:
        view = ctk.CTkFrame(parent, fg_color=C_CARD, corner_radius=12, border_width=1, border_color=C_BORDER)
        inner = ctk.CTkFrame(view, fg_color="transparent")
        inner.place(relx=0.5, rely=0.45, anchor="center")
        ctk.CTkLabel(inner, text="PDF", width=64, height=64, corner_radius=16, fg_color=C_HEAD,
                     text_color=C_ACCENT, font=F(16, "bold")).pack(pady=(0, 16))
        ctk.CTkLabel(inner, text="Escolha o extrato de faltas para começar", font=F(19, "bold"),
                     text_color=C_TEXT).pack()
        hint = ("No Inovar, exporte o «Extrato de Faltas da Turma» em PDF e selecione-o aqui.\n"
                "Os relatórios individuais são gerados automaticamente.")
        if IS_MAC:
            hint += "\nTambém pode arrastar o PDF para o ícone da aplicação na Dock."
        ctk.CTkLabel(inner, text=hint, font=F(13), text_color=C_MUTED, justify="center").pack(pady=(8, 18))
        row = ctk.CTkFrame(inner, fg_color="transparent")
        row.pack()
        btn_primary(row, "Escolher PDF…", self.choose_pdf, width=160).pack(side="left", padx=4)
        self.empty_settings_btn = btn_secondary(row, "Configurar email…", self.open_settings, width=160)
        self.empty_settings_btn.pack(side="left", padx=4)
        return view

    def _build_busy_view(self, parent) -> ctk.CTkFrame:
        view = ctk.CTkFrame(parent, fg_color=C_CARD, corner_radius=12, border_width=1, border_color=C_BORDER)
        inner = ctk.CTkFrame(view, fg_color="transparent")
        inner.place(relx=0.5, rely=0.45, anchor="center")
        self.busy_label = ctk.CTkLabel(inner, text="A ler o extrato…", font=F(17, "bold"), text_color=C_TEXT)
        self.busy_label.pack(pady=(0, 14))
        self.busy_bar = ctk.CTkProgressBar(inner, mode="indeterminate", width=320, progress_color=C_ACCENT)
        self.busy_bar.pack()
        return view

    def _show_view(self, name: str):
        for view in (self.table, self.empty_view, self.busy_view):
            view.grid_forget()
        target = {"table": self.table, "empty": self.empty_view, "busy": self.busy_view}[name]
        target.grid(row=2, column=0, sticky="nsew")
        if name == "busy":
            self.busy_bar.start()
        else:
            self.busy_bar.stop()
        has_items = name == "table" and bool(self.items)
        self.export_btn.configure(state="normal" if has_items else "disabled")
        if not has_items:
            self.send_btn.configure(state="disabled", text="Enviar selecionados")
        else:
            self.on_selection_changed()
        if name == "empty":
            if self.db.get_config("smtp_email"):
                self.empty_settings_btn.pack_forget()
            elif not self.empty_settings_btn.winfo_ismapped():
                self.empty_settings_btn.pack(side="left", padx=4)

    def _on_select_menu(self, choice: str):
        self.table.select_where(self._selectors[choice])
        self.select_menu.set("Selecionar…")

    def set_status(self, text: str):
        self.status.configure(text=text)

    # ── Painel lateral / cabeçalho ──
    def refresh_sidebar(self):
        n = self.db.count_students()
        last_excel = self.db.get_config("last_excel", "")
        if n:
            self.step1_value.configure(text=f"{n} alunos na base de dados")
            self.step1_sub.configure(text=last_excel or "")
            self.step1_badge.configure(text="✓", fg_color=C_SUCCESS)
        else:
            self.step1_value.configure(text="Ainda sem alunos")
            self.step1_sub.configure(text="Importe o Excel da turma")
            self.step1_badge.configure(text="1", fg_color=C_ACCENT)

        if self.parsed:
            info = self.parsed.info
            self.step2_value.configure(text=elide(os.path.basename(self.pdf_path or ""), 30))
            self.step2_sub.configure(text="  ·  ".join(x for x in (info.turma, info.periodo) if x))
            self.step2_badge.configure(text="✓", fg_color=C_SUCCESS)
            if not self.reprocess_btn.winfo_ismapped():
                self.reprocess_btn.pack(fill="x", pady=(4, 0))
        else:
            self.step2_value.configure(text="Nenhum PDF escolhido")
            self.step2_sub.configure(text="Extrato de Faltas da Turma (Inovar)")
            self.step2_badge.configure(text="2", fg_color=C_ACCENT)
            self.reprocess_btn.pack_forget()

    def refresh_header(self):
        for w in self.kpi_frame.winfo_children():
            w.destroy()
        if not self.parsed:
            self.subtitle.configure(text="Nenhum extrato carregado")
            return
        info = self.parsed.info
        parts = [info.turma_label, f"Período: {info.periodo}" if info.periodo else "",
                 f"Extrato emitido em {info.emitido}" if info.emitido else ""]
        self.subtitle.configure(text="   ·   ".join(p for p in parts if p))

        items = list(self.items.values())
        n_half = sum(1 for it in items if it.level == "alerta_metade")
        n_lim = sum(1 for it in items if it.level == "alerta_limite")
        n_per = sum(1 for it in items if it.record.faltas)
        chips = [(f"{len(items)} alunos", PILL_NEUTRAL), (f"{n_per} com faltas no período", PILL_NEUTRAL)]
        if n_half:
            chips.append((f"{n_half} metade do limite", LEVEL_PILLS["alerta_metade"]))
        if n_lim:
            chips.append((f"{n_lim} limite atingido", LEVEL_PILLS["alerta_limite"]))
        for text, palette in chips:
            pill(self.kpi_frame, text, palette, size=12, height=28).pack(side="left", padx=(0, 6))

    def on_selection_changed(self):
        n = len(self.table.selected())
        self.send_btn.configure(state="normal" if n and not self.sending else "disabled",
                                text=f"Enviar selecionados ({n})" if n else "Enviar selecionados")

    # ── Ficheiros ──
    def _initial_dir(self) -> str:
        d = self.db.get_config("last_dir", "")
        return d if d and os.path.isdir(d) else os.path.expanduser("~")

    def choose_pdf(self):
        if self.busy or self.sending:
            return
        path = filedialog.askopenfilename(parent=self, title="Escolher o Extrato de Faltas da Turma (PDF)",
                                          initialdir=self._initial_dir(),
                                          filetypes=[("PDF", "*.pdf"), ("Todos os ficheiros", "*.*")])
        if path:
            self.load_pdf(path)

    def load_pdf(self, path: str):
        if self.busy or self.sending:
            return
        self.db.set_config("last_dir", os.path.dirname(path))
        same = self.pdf_path == path
        if not same:
            self.custom_messages.clear()
        self.pdf_path = path
        self._start_processing(parse=True, selection=self.table.selection_state() if same else {},
                               keep_status=same)

    def reprocess(self):
        if self.pdf_path and not self.busy and not self.sending:
            self._start_processing(parse=True, selection=self.table.selection_state(), keep_status=True)

    def regenerate_reports(self):
        """Volta a gerar os relatórios (ex.: depois de alterar alunos ou limites)."""
        if self.parsed and not self.busy and not self.sending:
            self._start_processing(parse=False, selection=self.table.selection_state())

    def _start_processing(self, parse: bool, selection: Dict[int, bool], keep_status: bool = True):
        self.busy = True
        self.busy_label.configure(text="A ler o extrato de faltas…" if parse else "A atualizar os relatórios…")
        self._show_view("busy")
        pdf_path, parsed = self.pdf_path, self.parsed
        statuses = {p: it.status for p, it in self.items.items()} if keep_status else {}

        def worker():
            try:
                result = self.parser.parse(pdf_path) if parse else parsed
                items = self.build_items(result)
                for it in items:
                    it.status = statuses.get(it.processo, "")
                self.run_in_ui(self._on_processed, result, items, selection)
            except Exception as e:
                log.exception("Erro ao processar %s", pdf_path)
                self.run_in_ui(self._on_process_error, e)

        threading.Thread(target=worker, daemon=True).start()

    def build_items(self, parsed: ParsedExtract) -> List[ReportItem]:
        """Gera um relatório PDF por aluno com faltas injustificadas (corre fora da thread da interface)."""
        limits = LimitTable(self.db.get_all_disciplines())
        nome_dt = self.db.get_config("nome_dt", "Diretor(a) de Turma")
        info = parsed.info
        items = []
        for rec in sorted(parsed.students, key=lambda s: (s.numero, s.nome)):
            if not rec.has_unjustified:
                continue
            st = self.db.get_student_by_processo(rec.processo)
            nome = st["nome_aluno"] if st else rec.nome
            turma_label = info.turma_label or " ".join(x for x in ((st or {}).get("ano"), (st or {}).get("turma")) if x)
            path = os.path.join(self.session_dir, f"Relatorio_Faltas_{safe_filename(nome)}_{rec.processo}.pdf")
            self.reporter.generate(path, {
                "nome": nome,
                "numero": (st or {}).get("numero") or rec.numero,
                "processo": rec.processo,
                "nome_ee": (st or {}).get("nome_ee", ""),
                "is_inclusivo": bool((st or {}).get("is_inclusivo")),
                "turma_label": turma_label,
            }, rec, info, limits, nome_dt)
            items.append(ReportItem(
                processo=rec.processo,
                numero=(st or {}).get("numero") or rec.numero,
                nome=nome,
                nome_ee=(st or {}).get("nome_ee", ""),
                email=(st or {}).get("email_ee", ""),
                is_inclusivo=bool((st or {}).get("is_inclusivo")),
                in_db=st is not None,
                record=rec,
                level=compute_level(rec, limits),
                pdf_path=path,
            ))
        return items

    def _on_processed(self, parsed: ParsedExtract, items: List[ReportItem], selection: Dict[int, bool]):
        self.busy = False
        self.parsed = parsed
        self.items = {it.processo: it for it in items}
        self.refresh_sidebar()
        self.refresh_header()
        if not items:
            self._show_view("empty")
            messagebox.showinfo(APP_NAME, "O extrato foi lido, mas nenhum aluno tem faltas injustificadas.",
                                parent=self)
            return
        self.table.populate(items, selection)
        self.table.filter(self.search.get())
        self._show_view("table")
        missing = [it for it in items if not it.in_db]
        msg = f"{len(items)} relatórios gerados a partir de «{os.path.basename(parsed.path)}»."
        self.set_status(msg)
        if missing:
            names = "\n".join(f"  • {it.numero}. {it.nome} (proc. {it.processo})" for it in missing[:12])
            more = f"\n  … e mais {len(missing) - 12}" if len(missing) > 12 else ""
            messagebox.showwarning(
                APP_NAME,
                f"{len(missing)} aluno(s) do PDF não estão na lista de alunos, por isso não têm email:\n\n"
                f"{names}{more}\n\nImporte o Excel da turma (passo 1) ou adicione-os em Gerir › Alunos.",
                parent=self)

    def _on_process_error(self, exc: Exception):
        self.busy = False
        self._show_view("table" if self.items else "empty")
        messagebox.showerror(APP_NAME, f"Não foi possível ler o PDF.\n\n{exc}", parent=self)

    def import_students(self, path: Optional[str] = None):
        if self.busy or self.sending:
            return
        if not path:
            path = filedialog.askopenfilename(parent=self, title="Escolher a lista de alunos (Excel)",
                                              initialdir=self._initial_dir(),
                                              filetypes=[("Excel", "*.xlsx *.xlsm"), ("Todos os ficheiros", "*.*")])
        if not path:
            return
        self.db.set_config("last_dir", os.path.dirname(path))
        ImportDialog(self, path)

    def after_students_changed(self):
        self.refresh_sidebar()
        self.regenerate_reports()

    def export_reports(self):
        if not self.items:
            return
        chosen = self.table.selected() or list(self.items.keys())
        folder = filedialog.askdirectory(parent=self, title="Guardar os relatórios PDF na pasta…",
                                         initialdir=self._initial_dir())
        if not folder:
            return
        count = 0
        for p in chosen:
            item = self.items[p]
            if os.path.exists(item.pdf_path):
                shutil.copy2(item.pdf_path, os.path.join(folder, os.path.basename(item.pdf_path)))
                count += 1
        self.set_status(f"{count} relatórios guardados em {folder}")
        if messagebox.askyesno(APP_NAME, f"{count} relatórios guardados.\n\nAbrir a pasta?", parent=self):
            open_path(folder)

    def view_report(self, processo: int):
        item = self.items.get(processo)
        if not item or not os.path.exists(item.pdf_path):
            messagebox.showwarning(APP_NAME, "Relatório não encontrado. Volte a processar o PDF.", parent=self)
            return
        open_path(item.pdf_path)

    # ── Mensagens ──
    def placeholder_values(self, item: ReportItem) -> Dict[str, object]:
        info = self.parsed.info if self.parsed else ExtractInfo()
        return {
            "nome_aluno": item.nome,
            "nome_ee": item.nome_ee,
            "nome_dt": self.db.get_config("nome_dt", "Diretor(a) de Turma"),
            "turma": info.turma or "",
            "periodo": info.periodo or "indicado no relatório",
            "faltas_periodo": item.record.total_periodo,
            "faltas_ano": item.record.total_anual,
        }

    def compose_message(self, item: ReportItem) -> Dict[str, str]:
        tipo = "inclusivo" if item.is_inclusivo else item.level
        tpl = self.db.get_template(tipo) or self.db.get_template("normal") or DEFAULT_TEMPLATES["normal"]
        values = self.placeholder_values(item)
        return {"to": item.email, "subject": fill_template(tpl["assunto"], values),
                "body": fill_template(tpl["corpo"], values)}

    def message_for(self, processo: int) -> Dict[str, str]:
        return self.custom_messages.get(processo) or self.compose_message(self.items[processo])

    def edit_message(self, processo: int):
        if processo in self.items:
            MessageDialog(self, self.items[processo])

    # ── Envio ──
    def get_credentials(self, ask: bool = True) -> Optional[Dict]:
        user = self.db.get_config("smtp_email", "").strip()
        if not user:
            return None
        password = PasswordManager.get_password(user) or self.db.get_config("smtp_password", "") \
            or self.session_password
        if not password and ask:
            password = PasswordPrompt.ask(self, user)
            if password:
                self.session_password = password
        if not password:
            return None
        preset = self.db.get_config("smtp_preset", DEFAULT_PRESET)
        host = self.db.get_config("smtp_host", "") or SMTP_PRESETS.get(preset, SMTP_PRESETS[DEFAULT_PRESET])[0]
        port = int(self.db.get_config("smtp_port", "587") or 587)
        return dict(host=host, port=port, user=user, password=password,
                    from_name=self.db.get_config("nome_dt", ""),
                    bcc_self=self.db.get_config("bcc_self", "0") == "1")

    def _require_credentials(self) -> Optional[Dict]:
        creds = self.get_credentials()
        if not creds:
            if not self.db.get_config("smtp_email"):
                messagebox.showwarning(APP_NAME, "Configure primeiro a sua conta de email.", parent=self)
                self.open_settings()
            return None
        return creds

    def send_single(self, processo: int):
        item = self.items.get(processo)
        if not item or self.sending:
            return
        msg = self.message_for(processo)
        if not emails_valid(msg["to"]):
            messagebox.showwarning(APP_NAME, "Este aluno não tem um email de EE válido.", parent=self)
            return
        if not messagebox.askyesno(APP_NAME, f"Enviar o relatório de {item.nome} para:\n{msg['to']}?", parent=self):
            return
        self.start_sending([processo])

    def send_selected(self):
        if self.sending:
            return
        chosen = self.table.selected()
        if not chosen:
            return
        already = [self.items[p].nome for p in chosen if self.items[p].status == "sent"]
        if already:
            if not messagebox.askyesno(
                    APP_NAME, f"{len(already)} destes emails já foram enviados nesta sessão:\n\n"
                              + "\n".join(f"  • {n}" for n in already[:10])
                              + "\n\nEnviar novamente?", parent=self):
                chosen = [p for p in chosen if self.items[p].status != "sent"]
                if not chosen:
                    return
        if not messagebox.askyesno(APP_NAME, f"Enviar {len(chosen)} email(s) aos Encarregados de Educação?",
                                   parent=self):
            return
        self.start_sending(chosen)

    def start_sending(self, processos: List[int]):
        creds = self._require_credentials()
        if not creds:
            return
        jobs = []
        for p in processos:
            msg = self.message_for(p)
            jobs.append(dict(processo=p, nome=self.items[p].nome, to=split_emails(msg["to"]),
                             subject=msg["subject"], body=msg["body"], attachment=self.items[p].pdf_path))
        self.sending = True
        self.on_selection_changed()
        SendDialog(self, jobs, creds)

    def set_item_status(self, processo: int, status: str):
        if processo in self.items:
            self.items[processo].status = status
            self.table.refresh_row(processo)

    def on_sending_finished(self, sent: int, failed: int):
        self.sending = False
        self.on_selection_changed()
        self.set_status(f"Envio concluído: {sent} enviado(s), {failed} com erro.")

    # ── Janelas de gestão ──
    def open_students(self):
        StudentsWindow(self)

    def open_disciplines(self):
        DisciplinesWindow(self)

    def open_templates(self):
        TemplatesWindow(self)

    def open_settings(self):
        SettingsWindow(self)

    def show_about(self):
        AboutDialog(self)

    def on_close(self):
        if self.sending and not messagebox.askyesno(
                APP_NAME, "Ainda há emails a ser enviados. Sair mesmo assim?", parent=self):
            return
        self.quit()
        self.destroy()


# ══════════════════════════════════════════════════════════════════════
#  Diálogos
# ══════════════════════════════════════════════════════════════════════

class ImportDialog(BaseDialog):
    def __init__(self, app: MainApp, path: str):
        super().__init__(app, "Importar lista de alunos", 480, 400)
        self.app, self.path = app, path
        info = app.parsed.info if app.parsed else ExtractInfo()

        body = ctk.CTkFrame(self, fg_color="transparent")
        body.pack(fill="both", expand=True, padx=24, pady=(20, 0))
        ctk.CTkLabel(body, text="Importar lista de alunos", font=F(18, "bold"), text_color=C_TEXT,
                     anchor="w").pack(fill="x")
        ctk.CTkLabel(body, text=elide(os.path.basename(path), 60), font=F(12), text_color=C_MUTED,
                     anchor="w").pack(fill="x", pady=(2, 14))

        field_label(body, "Turma").pack(fill="x")
        self.turma = entry(body)
        self.turma.insert(0, info.turma or app.db.get_config("last_turma", "9º A"))
        self.turma.pack(fill="x", pady=(2, 10))
        field_label(body, "Curso / nível").pack(fill="x")
        self.curso = entry(body)
        self.curso.insert(0, info.curso or app.db.get_config("last_curso", "Ensino Básico 3º Ciclo"))
        self.curso.pack(fill="x", pady=(2, 12))

        n = app.db.count_students()
        self.replace = tk.BooleanVar(value=False)
        ctk.CTkCheckBox(body, text=f"Substituir a lista atual ({n} alunos serão apagados)" if n
                        else "Substituir a lista atual", variable=self.replace, font=F(13),
                        state="normal" if n else "disabled", checkbox_width=20, checkbox_height=20).pack(anchor="w")
        ctk.CTkLabel(body, text="Sem esta opção, os alunos existentes são atualizados pelo n.º de processo.",
                     font=F(11), text_color=C_MUTED, anchor="w", wraplength=420, justify="left").pack(
            fill="x", pady=(4, 0))

        bar = self.footer()
        btn_primary(bar, "Importar", self._do_import, width=120).pack(side="right")
        btn_secondary(bar, "Cancelar", self.close, width=100).pack(side="right", padx=8)

    def _do_import(self):
        try:
            n, skipped = self.app.db.import_from_excel(self.path, self.turma.get().strip(), self.curso.get().strip(),
                                                       replace_all=self.replace.get())
        except Exception as e:
            log.exception("Erro ao importar %s", self.path)
            messagebox.showerror(APP_NAME, f"Não foi possível importar o ficheiro.\n\n{e}", parent=self)
            return
        db = self.app.db
        db.set_config("last_excel", os.path.basename(self.path))
        db.set_config("last_turma", self.turma.get().strip())
        db.set_config("last_curso", self.curso.get().strip())
        self.close()
        extra = f"\n{skipped} linha(s) ignorada(s) por não terem processo ou nome." if skipped else ""
        messagebox.showinfo(APP_NAME, f"{n} alunos importados com sucesso.{extra}", parent=self.app)
        self.app.after_students_changed()


class PasswordPrompt(BaseDialog):
    def __init__(self, master, user: str):
        super().__init__(master, "Password do email", 420, 250)
        self.result: Optional[str] = None
        body = ctk.CTkFrame(self, fg_color="transparent")
        body.pack(fill="both", expand=True, padx=24, pady=(20, 0))
        ctk.CTkLabel(body, text="Introduza a password do email", font=F(16, "bold"), text_color=C_TEXT,
                     anchor="w").pack(fill="x")
        ctk.CTkLabel(body, text=user, font=F(12), text_color=C_MUTED, anchor="w").pack(fill="x", pady=(2, 12))
        self.pw = entry(body, show="•")
        self.pw.pack(fill="x")
        self.pw.bind("<Return>", lambda e: self._ok())
        ctk.CTkLabel(body, text="Fica apenas em memória até fechar a aplicação.", font=F(11),
                     text_color=C_MUTED, anchor="w").pack(fill="x", pady=(6, 0))
        bar = self.footer()
        btn_primary(bar, "Continuar", self._ok, width=110).pack(side="right")
        btn_secondary(bar, "Cancelar", self.close, width=100).pack(side="right", padx=8)
        self.after(150, self.pw.focus_set)

    def _ok(self):
        self.result = self.pw.get() or None
        self.close()

    @classmethod
    def ask(cls, master, user: str) -> Optional[str]:
        dlg = cls(master, user)
        master.wait_window(dlg)
        return dlg.result


class MessageDialog(BaseDialog):
    """Editar a mensagem de um aluno antes de enviar."""

    def __init__(self, app: MainApp, item: ReportItem):
        super().__init__(app, f"Mensagem — {item.nome}", 720, 620)
        self.app, self.item = app, item
        msg = app.message_for(item.processo)

        body = ctk.CTkFrame(self, fg_color="transparent")
        body.pack(fill="both", expand=True, padx=24, pady=(20, 0))
        ctk.CTkLabel(body, text=item.nome, font=F(18, "bold"), text_color=C_TEXT, anchor="w").pack(fill="x")
        sub = f"{LEVEL_LABELS[item.level]}  ·  {item.record.total_periodo} no período  ·  " \
              f"{item.record.total_anual} no ano"
        ctk.CTkLabel(body, text=sub, font=F(12), text_color=C_MUTED, anchor="w").pack(fill="x", pady=(2, 14))

        field_label(body, "Para (vários emails separados por ;)").pack(fill="x")
        self.to = entry(body)
        self.to.insert(0, msg["to"])
        self.to.pack(fill="x", pady=(2, 10))
        field_label(body, "Assunto").pack(fill="x")
        self.subject = entry(body)
        self.subject.insert(0, msg["subject"])
        self.subject.pack(fill="x", pady=(2, 10))
        field_label(body, "Mensagem").pack(fill="x")
        self.body = ctk.CTkTextbox(body, font=F(13), wrap="word", corner_radius=8, border_width=1,
                                   border_color=C_BORDER, fg_color=C_INPUT, text_color=C_TEXT)
        self.body.insert("1.0", msg["body"])
        self.body.pack(fill="both", expand=True, pady=(2, 8))

        att = ctk.CTkFrame(body, fg_color=C_HEAD, corner_radius=8)
        att.pack(fill="x")
        ctk.CTkLabel(att, text="Anexo:  " + os.path.basename(item.pdf_path), font=F(12), text_color=C_MUTED,
                     anchor="w").pack(side="left", padx=12, pady=6)
        btn_secondary(att, "Ver PDF", lambda: app.view_report(item.processo), width=80, height=28,
                      font=F(12)).pack(side="right", padx=8, pady=6)

        bar = self.footer()
        btn_primary(bar, "Enviar agora", self._send, width=130).pack(side="right")
        btn_secondary(bar, "Guardar", self._save, width=100).pack(side="right", padx=8)
        btn_ghost(bar, "Repor modelo", self._reset, width=120, anchor="center").pack(side="left")

    def _current(self) -> Dict[str, str]:
        return {"to": self.to.get().strip(), "subject": self.subject.get().strip(),
                "body": self.body.get("1.0", "end-1c")}

    def _save(self, close: bool = True) -> bool:
        msg = self._current()
        if msg["to"] and not emails_valid(msg["to"]):
            messagebox.showwarning(APP_NAME, "O endereço de email não parece válido.", parent=self)
            return False
        if msg == self.app.compose_message(self.item):
            self.app.custom_messages.pop(self.item.processo, None)
        else:
            self.app.custom_messages[self.item.processo] = msg
        self.app.table.refresh_row(self.item.processo)
        self.app.on_selection_changed()
        if close:
            self.close()
        return True

    def _send(self):
        if not emails_valid(self._current()["to"]):
            messagebox.showwarning(APP_NAME, "Indique um email de destino válido.", parent=self)
            return
        if self._save(close=False):
            self.close()
            self.app.start_sending([self.item.processo])

    def _reset(self):
        msg = self.app.compose_message(self.item)
        self.to.delete(0, "end")
        self.to.insert(0, msg["to"])
        self.subject.delete(0, "end")
        self.subject.insert(0, msg["subject"])
        self.body.delete("1.0", "end")
        self.body.insert("1.0", msg["body"])


class SendDialog(BaseDialog):
    """Janela de progresso do envio; o envio decorre numa thread separada."""

    def __init__(self, app: MainApp, jobs: List[Dict], creds: Dict):
        super().__init__(app, "Envio de emails", 600, 460)
        self.app, self.jobs, self.creds = app, jobs, creds
        self.cancel_event = threading.Event()
        self.done = False

        body = ctk.CTkFrame(self, fg_color="transparent")
        body.pack(fill="both", expand=True, padx=24, pady=(20, 0))
        self.title_lbl = ctk.CTkLabel(body, text=f"A enviar {len(jobs)} email(s)…", font=F(18, "bold"),
                                      text_color=C_TEXT, anchor="w")
        self.title_lbl.pack(fill="x")
        self.current = ctk.CTkLabel(body, text="A ligar ao servidor…", font=F(12), text_color=C_MUTED, anchor="w")
        self.current.pack(fill="x", pady=(2, 10))
        self.bar = ctk.CTkProgressBar(body, progress_color=C_ACCENT, height=8)
        self.bar.set(0)
        self.bar.pack(fill="x", pady=(0, 12))
        self.log_box = ctk.CTkTextbox(body, font=F(12), corner_radius=8, border_width=1, border_color=C_BORDER,
                                      fg_color=C_INPUT, text_color=C_TEXT)
        self.log_box.pack(fill="both", expand=True)
        self.log_box.configure(state="disabled")

        bar = self.footer()
        self.close_btn = btn_primary(bar, "Fechar", self.close, width=100, state="disabled")
        self.close_btn.pack(side="right")
        self.cancel_btn = btn_secondary(bar, "Parar envio", self._cancel, width=120)
        self.cancel_btn.pack(side="right", padx=8)

        threading.Thread(target=self._worker, daemon=True).start()

    def _ui(self, fn, *args):
        self.app.run_in_ui(lambda: fn(*args) if self.winfo_exists() else None)

    def _log(self, text: str):
        self.log_box.configure(state="normal")
        self.log_box.insert("end", text + "\n")
        self.log_box.see("end")
        self.log_box.configure(state="disabled")

    def _cancel(self):
        self.cancel_event.set()
        self.cancel_btn.configure(state="disabled", text="A parar…")

    def close(self):
        if not self.done:
            if messagebox.askyesno(APP_NAME, "Parar o envio dos restantes emails?", parent=self):
                self._cancel()
            return
        super().close()

    def _worker(self):
        sender = EmailSender(**self.creds)
        sent = failed = 0
        total = len(self.jobs)
        try:
            sender.connect()
            self._ui(self._log, f"Ligado a {self.creds['host']} como {self.creds['user']}.")
        except Exception as e:
            log.exception("Falha ao ligar ao SMTP")
            self._ui(self._log, "✗ " + friendly_smtp_error(e))
            for job in self.jobs:
                self.app.run_in_ui(self.app.set_item_status, job["processo"], "failed")
            self._ui(self._finish, 0, total, True)
            return

        for i, job in enumerate(self.jobs, start=1):
            if self.cancel_event.is_set():
                self._ui(self._log, "Envio interrompido.")
                break
            self.app.run_in_ui(self.app.set_item_status, job["processo"], "sending")
            line = f"[{i}/{total}] {job['nome']} → {', '.join(job['to'])}"
            self._ui(lambda t=line: self.current.configure(text=t))
            try:
                sender.send(job["to"], job["subject"], job["body"], job["attachment"])
                sent += 1
                self.app.run_in_ui(self.app.set_item_status, job["processo"], "sent")
                self._ui(self._log, f"✓ {job['nome']}  ({', '.join(job['to'])})")
            except Exception as e:
                failed += 1
                log.exception("Falha no envio para %s", job["to"])
                self.app.run_in_ui(self.app.set_item_status, job["processo"], "failed")
                self._ui(self._log, f"✗ {job['nome']}: {friendly_smtp_error(e)}")
            self._ui(self.bar.set, i / total)
            time.sleep(0.3)
        sender.close()
        self._ui(self._finish, sent, failed, False)

    def _finish(self, sent: int, failed: int, connection_failed: bool):
        self.done = True
        self.app.on_sending_finished(sent, failed)
        self.cancel_btn.configure(state="disabled")
        self.close_btn.configure(state="normal")
        if connection_failed:
            self.title_lbl.configure(text="Não foi possível ligar ao servidor", text_color=C_DANGER)
            self.current.configure(text="Verifique as configurações de email.")
        else:
            self.title_lbl.configure(text="Envio concluído" if not failed else "Envio concluído com erros",
                                     text_color=C_SUCCESS if not failed else C_WARN)
            self.current.configure(text=f"{sent} enviado(s)  ·  {failed} com erro")
            self.bar.set(1)


class StudentDialog(BaseDialog):
    def __init__(self, win: "StudentsWindow", student: Optional[Dict]):
        super().__init__(win, "Editar aluno" if student else "Adicionar aluno", 520, 640)
        self.win, self.student = win, student
        s = student or {}

        body = ctk.CTkFrame(self, fg_color="transparent")
        body.pack(fill="both", expand=True, padx=24, pady=(20, 0))
        ctk.CTkLabel(body, text="Editar aluno" if student else "Adicionar aluno", font=F(18, "bold"),
                     text_color=C_TEXT, anchor="w").pack(fill="x", pady=(0, 12))

        self.vars: Dict[str, ctk.CTkEntry] = {}
        row = ctk.CTkFrame(body, fg_color="transparent")
        row.pack(fill="x")
        row.grid_columnconfigure((0, 1), weight=1)
        for col, (key, label) in enumerate((("numero", "N.º"), ("processo", "N.º de processo"))):
            cell = ctk.CTkFrame(row, fg_color="transparent")
            cell.grid(row=0, column=col, sticky="ew", padx=(0, 8) if col == 0 else (8, 0))
            field_label(cell, label).pack(fill="x")
            e = entry(cell)
            e.insert(0, str(s.get(key) or ""))
            if key == "processo" and student:
                e.configure(state="disabled", text_color=C_MUTED)
            e.pack(fill="x", pady=(2, 10))
            self.vars[key] = e
        for key, label in (("nome_aluno", "Nome do aluno"), ("nome_ee", "Nome do Encarregado de Educação"),
                           ("email_ee", "Email do EE (vários separados por ;)"), ("ano", "Turma"),
                           ("turma", "Curso / nível")):
            field_label(body, label).pack(fill="x")
            e = entry(body)
            e.insert(0, str(s.get(key) or ""))
            e.pack(fill="x", pady=(2, 10))
            self.vars[key] = e
        self.incl = tk.BooleanVar(value=bool(s.get("is_inclusivo")))
        ctk.CTkCheckBox(body, text="Aluno abrangido pela Educação Inclusiva", variable=self.incl, font=F(13),
                        checkbox_width=20, checkbox_height=20).pack(anchor="w", pady=(4, 0))

        bar = self.footer()
        btn_primary(bar, "Guardar", self._save, width=110).pack(side="right")
        btn_secondary(bar, "Cancelar", self.close, width=100).pack(side="right", padx=8)

    def _save(self):
        data = {k: e.get().strip() for k, e in self.vars.items()}
        processo = self.student["processo"] if self.student else DatabaseManager._to_int(data["processo"])
        if not processo:
            messagebox.showwarning(APP_NAME, "Indique um número de processo válido.", parent=self)
            return
        if not data["nome_aluno"]:
            messagebox.showwarning(APP_NAME, "Indique o nome do aluno.", parent=self)
            return
        if data["email_ee"] and not emails_valid(data["email_ee"]):
            if not messagebox.askyesno(APP_NAME, "O email não parece válido. Guardar mesmo assim?", parent=self):
                return
        db = self.win.app.db
        if not self.student and db.get_student_by_processo(processo):
            messagebox.showwarning(APP_NAME, f"Já existe um aluno com o processo {processo}.", parent=self)
            return
        db.save_student({
            "processo": processo,
            "numero": DatabaseManager._to_int(data["numero"]),
            "nome_aluno": data["nome_aluno"],
            "nome_ee": data["nome_ee"],
            "email_ee": data["email_ee"],
            "ano": data["ano"],
            "turma": data["turma"],
            "is_inclusivo": 1 if self.incl.get() else 0,
        })
        self.close()
        self.win.changed = True
        self.win.refresh()


class StudentsWindow(BaseDialog):
    def __init__(self, app: MainApp):
        super().__init__(app, "Alunos", 1000, 640)
        self.app = app
        self.changed = False

        top = ctk.CTkFrame(self, fg_color="transparent")
        top.pack(fill="x", padx=24, pady=(20, 12))
        ctk.CTkLabel(top, text="Alunos", font=F(20, "bold"), text_color=C_TEXT).pack(side="left")
        self.count_lbl = ctk.CTkLabel(top, text="", font=F(13), text_color=C_MUTED)
        self.count_lbl.pack(side="left", padx=(10, 0), pady=(4, 0))
        btn_primary(top, "Adicionar aluno", lambda: StudentDialog(self, None), width=140).pack(side="right")
        btn_secondary(top, "Importar Excel…", self._import, width=140).pack(side="right", padx=8)
        self.search = entry(top, placeholder_text="Pesquisar…", width=200)
        self.search.pack(side="right", padx=(0, 8))
        self.search.bind("<KeyRelease>", lambda e: self.refresh())

        card = ctk.CTkFrame(self, fg_color=C_CARD, corner_radius=12, border_width=1, border_color=C_BORDER)
        card.pack(fill="both", expand=True, padx=24)
        self.list = ctk.CTkScrollableFrame(card, fg_color=C_CARD, corner_radius=0,
                                           scrollbar_button_color=C_BORDER)
        self.list.pack(fill="both", expand=True, padx=4, pady=4)
        for i, (minsize, weight) in enumerate(((40, 0), (80, 0), (220, 3), (180, 2), (220, 2), (40, 0), (170, 0))):
            self.list.grid_columnconfigure(i, minsize=minsize, weight=weight)

        bar = self.footer()
        btn_primary(bar, "Fechar", self.close, width=100).pack(side="right")
        btn_ghost(bar, "Apagar todos os alunos…", self._delete_all, width=190, text_color=C_DANGER,
                  anchor="center").pack(side="left")
        self.refresh()

    def refresh(self):
        for w in self.list.winfo_children():
            w.destroy()
        for i, title in enumerate(("Nº", "Processo", "Aluno", "Enc. de Educação", "Email", "EI")):
            ctk.CTkLabel(self.list, text=title.upper(), font=F(11, "bold"), text_color=C_MUTED,
                         anchor="w" if i in (2, 3, 4) else "center").grid(
                row=0, column=i, sticky="w" if i in (2, 3, 4) else "", padx=6, pady=(4, 6))
        needle = strip_accents(self.search.get()).lower().strip()
        students = self.app.db.get_all_students()
        shown = 0
        for s in students:
            hay = strip_accents(f"{s['numero']} {s['processo']} {s['nome_aluno']} {s['nome_ee']} {s['email_ee']}").lower()
            if needle and needle not in hay:
                continue
            r = 1 + shown * 2
            shown += 1
            ctk.CTkFrame(self.list, height=1, fg_color=C_BORDER, corner_radius=0).grid(
                row=r, column=0, columnspan=7, sticky="ew")
            cells = [
                (str(s["numero"] or "—"), C_MUTED, "normal", ""),
                (str(s["processo"]), C_MUTED, "normal", ""),
                (elide(s["nome_aluno"], 32), C_TEXT, "bold", "w"),
                (elide(s["nome_ee"] or "—", 26), C_TEXT, "normal", "w"),
            ]
            for c, (text, color, weight, sticky) in enumerate(cells):
                ctk.CTkLabel(self.list, text=text, font=F(13, weight), text_color=color, anchor="w").grid(
                    row=r + 1, column=c, sticky=sticky, padx=6, pady=7)
            email = s["email_ee"]
            ok = emails_valid(email)
            ctk.CTkLabel(self.list, text=elide(email, 32) if email else "Sem email", font=F(12),
                         text_color=C_MUTED if ok else C_DANGER, anchor="w").grid(row=r + 1, column=4, sticky="w",
                                                                                   padx=6)
            if s["is_inclusivo"]:
                pill(self.list, "EI", PILL_EI).grid(row=r + 1, column=5)
            acts = ctk.CTkFrame(self.list, fg_color="transparent")
            acts.grid(row=r + 1, column=6, sticky="e", padx=4)
            btn_secondary(acts, "Editar", lambda st=s: StudentDialog(self, st), width=64, height=28,
                          font=F(12)).pack(side="left", padx=2)
            btn_secondary(acts, "Remover", lambda st=s: self._delete(st), width=76, height=28, font=F(12),
                          text_color=C_DANGER).pack(side="left", padx=2)
        self.count_lbl.configure(text=f"{len(students)} na base de dados")
        if not students:
            ctk.CTkLabel(self.list, text="Ainda não há alunos. Importe o Excel da turma ou adicione manualmente.",
                         font=F(13), text_color=C_MUTED).grid(row=2, column=0, columnspan=7, pady=40)

    def _import(self):
        path = filedialog.askopenfilename(parent=self, title="Escolher a lista de alunos (Excel)",
                                          initialdir=self.app._initial_dir(),
                                          filetypes=[("Excel", "*.xlsx *.xlsm"), ("Todos os ficheiros", "*.*")])
        if path:
            self.changed = False  # a importação já atualiza a janela principal
            super().close()
            self.app.import_students(path)

    def _delete(self, student: Dict):
        if messagebox.askyesno(APP_NAME, f"Remover {student['nome_aluno']} da lista de alunos?", parent=self):
            self.app.db.delete_student(student["processo"])
            self.changed = True
            self.refresh()

    def _delete_all(self):
        n = self.app.db.count_students()
        if n and messagebox.askyesno(APP_NAME, f"Apagar os {n} alunos da base de dados?\n\n"
                                               "Útil no início de um novo ano letivo. Não pode ser desfeito.",
                                     icon="warning", parent=self):
            self.app.db.delete_all_students()
            self.changed = True
            self.refresh()

    def close(self):
        super().close()
        if self.changed:
            self.app.after_students_changed()


class DisciplinesWindow(BaseDialog):
    def __init__(self, app: MainApp):
        super().__init__(app, "Disciplinas e limites", 680, 660)
        self.app = app
        self.entries: Dict[str, ctk.CTkEntry] = {}
        self.dirty = False

        top = ctk.CTkFrame(self, fg_color="transparent")
        top.pack(fill="x", padx=24, pady=(20, 10))
        ctk.CTkLabel(top, text="Disciplinas e limites de faltas", font=F(20, "bold"), text_color=C_TEXT,
                     anchor="w").pack(fill="x")
        ctk.CTkLabel(top, text="Limite anual de faltas injustificadas por disciplina. É usado para calcular a "
                               "coluna «Situação» e o tipo de mensagem enviada.", font=F(12),
                     text_color=C_MUTED, anchor="w", justify="left", wraplength=620).pack(fill="x", pady=(2, 0))

        card = ctk.CTkFrame(self, fg_color=C_CARD, corner_radius=12, border_width=1, border_color=C_BORDER)
        card.pack(fill="both", expand=True, padx=24)
        self.list = ctk.CTkScrollableFrame(card, fg_color=C_CARD, corner_radius=0, scrollbar_button_color=C_BORDER)
        self.list.pack(fill="both", expand=True, padx=4, pady=4)
        self.list.grid_columnconfigure(0, weight=1)

        add = ctk.CTkFrame(self, fg_color="transparent")
        add.pack(fill="x", padx=24, pady=(12, 0))
        self.new_name = entry(add, placeholder_text="Nova disciplina")
        self.new_name.pack(side="left", fill="x", expand=True)
        self.new_limit = entry(add, placeholder_text="Limite", width=80)
        self.new_limit.pack(side="left", padx=8)
        btn_secondary(add, "Adicionar", self._add, width=100).pack(side="left")

        bar = self.footer()
        btn_primary(bar, "Guardar", self._save, width=110).pack(side="right")
        btn_secondary(bar, "Cancelar", self.close, width=100).pack(side="right", padx=8)
        self._build_rows()

    def _pdf_disciplines_without_limit(self) -> List[str]:
        if not self.app.parsed:
            return []
        limits = LimitTable(self.app.db.get_all_disciplines())
        seen, out = set(), []
        for st in self.app.parsed.students:
            for disc in st.summary_by_discipline():
                key = normalize_discipline(disc)
                if key not in seen and limits.get(disc) is None:
                    seen.add(key)
                    out.append(disc)
        return out

    def _build_rows(self):
        typed = {name: e.get() for name, e in self.entries.items()}
        for w in self.list.winfo_children():
            w.destroy()
        current = self.app.db.get_all_disciplines()
        rows = [(name, typed.get(name, format_limit(limit)), False) for name, limit in current.items()]
        rows += [(name, typed.get(name, ""), True)
                 for name in self._pdf_disciplines_without_limit() if name not in current]
        ctk.CTkLabel(self.list, text="DISCIPLINA", font=F(11, "bold"), text_color=C_MUTED, anchor="w").grid(
            row=0, column=0, sticky="w", padx=8, pady=(4, 6))
        ctk.CTkLabel(self.list, text="LIMITE", font=F(11, "bold"), text_color=C_MUTED).grid(
            row=0, column=1, padx=8, pady=(4, 6))
        self.entries = {}
        for i, (name, limit, from_pdf) in enumerate(rows):
            r = 1 + i * 2
            ctk.CTkFrame(self.list, height=1, fg_color=C_BORDER, corner_radius=0).grid(
                row=r, column=0, columnspan=3, sticky="ew")
            cell = ctk.CTkFrame(self.list, fg_color="transparent")
            cell.grid(row=r + 1, column=0, sticky="w", padx=8, pady=6)
            ctk.CTkLabel(cell, text=name, font=F(13), text_color=C_TEXT, anchor="w").pack(side="left")
            if from_pdf:
                pill(cell, "no PDF, sem limite", LEVEL_PILLS["alerta_metade"]).pack(side="left", padx=(8, 0))
            e = entry(self.list, width=70, height=30, justify="center")
            e.insert(0, limit)
            e.grid(row=r + 1, column=1, padx=8)
            self.entries[name] = e
            if not from_pdf:
                btn_ghost(self.list, "Remover", lambda n=name: self._remove(n), width=80, height=28,
                          text_color=C_DANGER, anchor="center", font=F(12)).grid(row=r + 1, column=2, padx=4)

    def _parse_limit(self, text: str) -> Optional[float]:
        text = text.strip().replace(",", ".")
        if not text:
            return None
        value = float(text)
        if value < 0:
            raise ValueError
        return value

    def _add(self):
        name = self.new_name.get().strip()
        try:
            limit = self._parse_limit(self.new_limit.get())
        except ValueError:
            messagebox.showwarning(APP_NAME, "O limite tem de ser um número.", parent=self)
            return
        if not name or limit is None:
            messagebox.showwarning(APP_NAME, "Indique o nome da disciplina e o limite.", parent=self)
            return
        self.app.db.update_discipline(name, limit)
        self.new_name.delete(0, "end")
        self.new_limit.delete(0, "end")
        self.dirty = True
        self._build_rows()

    def _remove(self, name: str):
        if messagebox.askyesno(APP_NAME, f"Remover a disciplina «{name}»?", parent=self):
            self.app.db.delete_discipline(name)
            self.entries.pop(name, None)
            self.dirty = True
            self._build_rows()

    def _save(self):
        db = self.app.db
        existing = db.get_all_disciplines()
        try:
            values = {name: self._parse_limit(e.get()) for name, e in self.entries.items()}
        except ValueError:
            messagebox.showwarning(APP_NAME, "Os limites têm de ser números (ex.: 4 ou 4,5).", parent=self)
            return
        for name, value in values.items():
            if value is None:
                if name in existing:
                    messagebox.showwarning(APP_NAME, f"Indique o limite de «{name}».", parent=self)
                    return
                continue
            db.update_discipline(name, value)
        super().close()
        self.app.regenerate_reports()

    def close(self):
        super().close()
        if self.dirty:
            self.app.regenerate_reports()


class TemplatesWindow(BaseDialog):
    TYPES = [
        ("normal", "Normal", "Situação normal (abaixo de metade do limite em todas as disciplinas)."),
        ("alerta_metade", "Metade do limite", "Quando o aluno atinge 50% do limite anual numa disciplina."),
        ("alerta_limite", "Limite atingido", "Quando o aluno atinge ou ultrapassa o limite anual numa disciplina."),
        ("inclusivo", "Educação Inclusiva", "Para alunos abrangidos pela Educação Inclusiva (substitui os outros)."),
    ]
    PLACEHOLDERS = [
        ("{nome_aluno}", "Nome do aluno"),
        ("{nome_ee}", "Nome do EE"),
        ("{nome_dt}", "Nome do DT"),
        ("{turma}", "Turma"),
        ("{periodo}", "Período do extrato"),
        ("{faltas_periodo}", "N.º faltas no período"),
        ("{faltas_ano}", "N.º faltas no ano"),
    ]

    def __init__(self, app: MainApp):
        super().__init__(app, "Mensagens de email", 820, 700)
        self.app = app
        self.current: Optional[str] = None
        self.label_to_type = {label: tipo for tipo, label, _ in self.TYPES}

        top = ctk.CTkFrame(self, fg_color="transparent")
        top.pack(fill="x", padx=24, pady=(20, 10))
        ctk.CTkLabel(top, text="Mensagens de email", font=F(20, "bold"), text_color=C_TEXT, anchor="w").pack(
            fill="x")
        ctk.CTkLabel(top, text="A mensagem enviada depende da situação do aluno. Clique num campo abaixo "
                               "para o inserir no texto.", font=F(12), text_color=C_MUTED, anchor="w").pack(
            fill="x", pady=(2, 12))
        self.seg = ctk.CTkSegmentedButton(top, values=[label for _, label, _ in self.TYPES],
                                          command=self._on_switch, font=F(13), height=32)
        self.seg.pack(fill="x")
        self.desc = ctk.CTkLabel(top, text="", font=F(12), text_color=C_MUTED, anchor="w")
        self.desc.pack(fill="x", pady=(8, 0))

        body = ctk.CTkFrame(self, fg_color="transparent")
        body.pack(fill="both", expand=True, padx=24)
        field_label(body, "Assunto").pack(fill="x")
        self.subject = entry(body)
        self.subject.pack(fill="x", pady=(2, 10))
        field_label(body, "Mensagem").pack(fill="x")
        self.body = ctk.CTkTextbox(body, font=F(13), wrap="word", corner_radius=8, border_width=1,
                                   border_color=C_BORDER, fg_color=C_INPUT, text_color=C_TEXT)
        self.body.pack(fill="both", expand=True, pady=(2, 10))
        self._last_focus = self.body

        chips = ctk.CTkFrame(body, fg_color="transparent")
        chips.pack(fill="x")
        for i, (ph, desc) in enumerate(self.PLACEHOLDERS):
            b = btn_secondary(chips, ph, lambda p=ph: self._insert(p), height=26, font=F(11), corner_radius=13,
                              width=text_width(ph, 11, padding=24))
            b.grid(row=i // 4, column=i % 4, sticky="w", padx=(0, 6), pady=3)
        self.subject.bind("<FocusIn>", lambda e: setattr(self, "_last_focus", self.subject))
        self.body.bind("<FocusIn>", lambda e: setattr(self, "_last_focus", self.body))

        bar = self.footer()
        btn_primary(bar, "Guardar", self._save, width=110).pack(side="right")
        btn_secondary(bar, "Fechar", self.close, width=100).pack(side="right", padx=8)
        btn_ghost(bar, "Restaurar texto original", self._restore, width=190, anchor="center").pack(side="left")

        self.seg.set(self.TYPES[0][1])
        self._load("normal")

    def _load(self, tipo: str):
        self.current = tipo
        tpl = self.app.db.get_template(tipo) or DEFAULT_TEMPLATES[tipo]
        self.subject.delete(0, "end")
        self.subject.insert(0, tpl["assunto"])
        self.body.delete("1.0", "end")
        self.body.insert("1.0", tpl["corpo"])
        self.desc.configure(text=next(d for t, _, d in self.TYPES if t == tipo))
        self._loaded = (tpl["assunto"], tpl["corpo"])

    def _dirty(self) -> bool:
        return (self.subject.get(), self.body.get("1.0", "end-1c")) != getattr(self, "_loaded", None)

    def _on_switch(self, label: str):
        tipo = self.label_to_type[label]
        if tipo == self.current:
            return
        if self._dirty():
            answer = messagebox.askyesnocancel(APP_NAME, "Guardar as alterações a esta mensagem?", parent=self)
            if answer is None:
                self.seg.set(next(lbl for t, lbl, _ in self.TYPES if t == self.current))
                return
            if answer and not self._save(quiet=True):
                return
        self._load(tipo)

    def _insert(self, text: str):
        target = self._last_focus
        if target is self.subject:
            self.subject.insert("insert", text)
        else:
            self.body.insert("insert", text)
        target.focus_set()

    def _save(self, quiet: bool = False) -> bool:
        assunto, corpo = self.subject.get().strip(), self.body.get("1.0", "end-1c").strip()
        if not assunto or not corpo:
            messagebox.showwarning(APP_NAME, "O assunto e a mensagem não podem estar vazios.", parent=self)
            return False
        self.app.db.update_template(self.current, assunto, corpo)
        self._loaded = (self.subject.get(), self.body.get("1.0", "end-1c"))
        if not quiet:
            self.app.set_status("Mensagem guardada.")
            messagebox.showinfo(APP_NAME, "Mensagem guardada.", parent=self)
        return True

    def _restore(self):
        if messagebox.askyesno(APP_NAME, "Repor o texto original desta mensagem?", parent=self):
            self.app.db.restore_template(self.current)
            self._load(self.current)

    def close(self):
        if self._dirty():
            answer = messagebox.askyesnocancel(APP_NAME, "Guardar as alterações antes de fechar?", parent=self)
            if answer is None:
                return
            if answer and not self._save(quiet=True):
                return
        super().close()


class SettingsWindow(BaseDialog):
    def __init__(self, app: MainApp):
        super().__init__(app, "Configurações", 560, 820)
        self.app = app
        db = app.db

        scroll = ctk.CTkScrollableFrame(self, fg_color="transparent")
        scroll.pack(fill="both", expand=True, padx=12, pady=(12, 0))
        body = ctk.CTkFrame(scroll, fg_color="transparent")
        body.pack(fill="both", expand=True, padx=12)

        ctk.CTkLabel(body, text="Configurações", font=F(20, "bold"), text_color=C_TEXT, anchor="w").pack(
            fill="x", pady=(4, 12))

        sec = self._section(body, "Diretor(a) de Turma")
        field_label(sec, "Nome (aparece nos emails e nos relatórios)").pack(fill="x")
        self.nome_dt = entry(sec)
        self.nome_dt.insert(0, db.get_config("nome_dt", "Diretor(a) de Turma"))
        self.nome_dt.pack(fill="x", pady=(2, 4))

        sec = self._section(body, "Aparência")
        current = {v: k for k, v in APPEARANCE.items()}.get(db.get_config("appearance", "System"), "Automático")
        self.appearance = ctk.CTkSegmentedButton(sec, values=list(APPEARANCE.keys()), command=self._set_appearance,
                                                 font=F(13), height=32)
        self.appearance.set(current)
        self.appearance.pack(fill="x", pady=(2, 4))

        sec = self._section(body, "Conta de email")
        field_label(sec, "Email").pack(fill="x")
        self.email = entry(sec)
        self.email.insert(0, db.get_config("smtp_email", ""))
        self.email.pack(fill="x", pady=(2, 10))
        field_label(sec, "Password").pack(fill="x")
        pw_row = ctk.CTkFrame(sec, fg_color="transparent")
        pw_row.pack(fill="x", pady=(2, 8))
        self.password = entry(pw_row, show="•")
        self.password.pack(side="left", fill="x", expand=True)
        stored = PasswordManager.get_password(db.get_config("smtp_email", "")) or db.get_config("smtp_password", "")
        if stored:
            self.password.insert(0, stored)
        self.show_pw = False
        self.show_btn = btn_secondary(pw_row, "Mostrar", self._toggle_pw, width=80)
        self.show_btn.pack(side="left", padx=(8, 0))
        where = "no Porta-chaves do macOS" if IS_MAC else "no Gestor de Credenciais do Windows" if IS_WIN \
            else "no cofre de passwords do sistema"
        self.save_pw = tk.BooleanVar(value=bool(stored) or not db.get_config("smtp_email"))
        ctk.CTkCheckBox(sec, text=f"Guardar a password {where}" if KEYRING_AVAILABLE
                        else "Guardar a password (base de dados local)", variable=self.save_pw, font=F(13),
                        checkbox_width=20, checkbox_height=20).pack(anchor="w", pady=(0, 4))

        sec = self._section(body, "Servidor de envio (SMTP)")
        preset = db.get_config("smtp_preset", DEFAULT_PRESET)
        if preset not in SMTP_PRESETS:
            preset = "Outro servidor"
        field_label(sec, "Serviço").pack(fill="x")
        self.preset = ctk.CTkOptionMenu(sec, values=list(SMTP_PRESETS.keys()), command=self._on_preset,
                                        height=34, corner_radius=8, font=F(13), dropdown_font=F(13))
        self.preset.set(preset)
        self.preset.pack(fill="x", pady=(2, 10))
        row = ctk.CTkFrame(sec, fg_color="transparent")
        row.pack(fill="x")
        c1 = ctk.CTkFrame(row, fg_color="transparent")
        c1.pack(side="left", fill="x", expand=True)
        field_label(c1, "Servidor").pack(fill="x")
        self.host = entry(c1)
        self.host.insert(0, db.get_config("smtp_host", "") or SMTP_PRESETS[preset][0] or "")
        self.host.pack(fill="x", pady=(2, 4))
        c2 = ctk.CTkFrame(row, fg_color="transparent")
        c2.pack(side="left", padx=(10, 0))
        field_label(c2, "Porta").pack(fill="x")
        self.port = entry(c2, width=80)
        self.port.insert(0, db.get_config("smtp_port", "587"))
        self.port.pack(pady=(2, 4))
        self.hint = ctk.CTkLabel(sec, text="", font=F(11), text_color=C_MUTED, anchor="w", justify="left",
                                 wraplength=470)
        self.hint.pack(fill="x", pady=(4, 6))
        self.bcc = tk.BooleanVar(value=db.get_config("bcc_self", "0") == "1")
        ctk.CTkCheckBox(sec, text="Enviar-me uma cópia oculta (Bcc) de cada email", variable=self.bcc,
                        font=F(13), checkbox_width=20, checkbox_height=20).pack(anchor="w", pady=(2, 4))
        self._update_hint(preset)

        bar = self.footer()
        btn_primary(bar, "Guardar", self._save, width=110).pack(side="right")
        btn_secondary(bar, "Cancelar", self.close, width=100).pack(side="right", padx=8)
        self.test_btn = btn_secondary(bar, "Testar ligação", self._test, width=130)
        self.test_btn.pack(side="left")

    def _section(self, parent, title: str) -> ctk.CTkFrame:
        card = ctk.CTkFrame(parent, fg_color=C_CARD, corner_radius=12, border_width=1, border_color=C_BORDER)
        card.pack(fill="x", pady=(0, 12))
        ctk.CTkLabel(card, text=title, font=F(14, "bold"), text_color=C_TEXT, anchor="w").pack(
            fill="x", padx=16, pady=(12, 6))
        inner = ctk.CTkFrame(card, fg_color="transparent")
        inner.pack(fill="x", padx=16, pady=(0, 12))
        return inner

    def _set_appearance(self, label: str):
        mode = APPEARANCE.get(label, "System")
        ctk.set_appearance_mode(mode)
        self.app.db.set_config("appearance", mode)

    def _toggle_pw(self):
        self.show_pw = not self.show_pw
        self.password.configure(show="" if self.show_pw else "•")
        self.show_btn.configure(text="Ocultar" if self.show_pw else "Mostrar")

    def _on_preset(self, preset: str):
        host, port = SMTP_PRESETS[preset]
        if host:
            self.host.delete(0, "end")
            self.host.insert(0, host)
            self.port.delete(0, "end")
            self.port.insert(0, str(port))
        self._update_hint(preset)

    def _update_hint(self, preset: str):
        hints = {
            "Gmail": "No Gmail é necessária uma «palavra-passe de aplicação» (Conta Google › Segurança › "
                     "Verificação em dois passos › Palavras-passe de aplicações).",
            "Microsoft 365": "Contas escolares Microsoft 365: o administrador tem de permitir «SMTP autenticado». "
                             "Se a verificação em dois passos estiver ativa, use uma palavra-passe de aplicação.",
            "Outlook / Hotmail": "Contas Outlook.com/Hotmail. Se a verificação em dois passos estiver ativa, "
                                 "use uma palavra-passe de aplicação.",
        }
        self.hint.configure(text=hints.get(preset, "Indique o servidor SMTP e a porta (normalmente 587)."))

    def _values(self) -> Optional[Dict]:
        try:
            port = int(self.port.get().strip() or 587)
        except ValueError:
            messagebox.showwarning(APP_NAME, "A porta tem de ser um número (normalmente 587).", parent=self)
            return None
        return dict(host=self.host.get().strip(), port=port, user=self.email.get().strip(),
                    password=self.password.get(), from_name=self.nome_dt.get().strip(), bcc_self=self.bcc.get())

    def _save(self):
        v = self._values()
        if v is None:
            return
        if v["user"] and not EMAIL_RE.match(v["user"]):
            messagebox.showwarning(APP_NAME, "O email não parece válido.", parent=self)
            return
        db = self.app.db
        old_user = db.get_config("smtp_email", "")
        db.set_config("nome_dt", v["from_name"] or "Diretor(a) de Turma")
        db.set_config("smtp_email", v["user"])
        db.set_config("smtp_preset", self.preset.get())
        db.set_config("smtp_host", v["host"])
        db.set_config("smtp_port", str(v["port"]))
        db.set_config("bcc_self", "1" if v["bcc_self"] else "0")
        if old_user and old_user != v["user"]:
            PasswordManager.delete_password(old_user)
        if self.save_pw.get() and v["password"]:
            if PasswordManager.save_password(v["user"], v["password"]):
                db.set_config("smtp_password", "")
            else:
                db.set_config("smtp_password", v["password"])
        else:
            db.set_config("smtp_password", "")
            PasswordManager.delete_password(v["user"])
            self.app.session_password = v["password"] or None
        super().close()
        self.app.set_status("Configurações guardadas.")
        if self.app.parsed:
            self.app.regenerate_reports()  # o nome do DT aparece nos relatórios
        elif not self.app.items:
            self.app._show_view("empty")

    def _test(self):
        v = self._values()
        if v is None:
            return
        if not v["user"] or not v["password"] or not v["host"]:
            messagebox.showwarning(APP_NAME, "Preencha o email, a password e o servidor.", parent=self)
            return
        self.test_btn.configure(state="disabled", text="A testar…")

        def worker():
            sender = EmailSender(**v)
            try:
                sender.connect()
                sender.close()
                self.app.run_in_ui(self._test_done, True, "Ligação estabelecida com sucesso.")
            except Exception as e:
                log.warning("Teste SMTP falhou: %s", e)
                self.app.run_in_ui(self._test_done, False, friendly_smtp_error(e))

        threading.Thread(target=worker, daemon=True).start()

    def _test_done(self, ok: bool, message: str):
        if not self.winfo_exists():
            return
        self.test_btn.configure(state="normal", text="Testar ligação")
        if ok:
            messagebox.showinfo(APP_NAME, "✓ " + message, parent=self)
        else:
            messagebox.showerror(APP_NAME, message, parent=self)


class AboutDialog(BaseDialog):
    def __init__(self, app: MainApp):
        super().__init__(app, f"Sobre {APP_NAME}", 560, 600)
        self.app = app
        body = ctk.CTkFrame(self, fg_color="transparent")
        body.pack(fill="both", expand=True, padx=26, pady=(22, 0))
        head = ctk.CTkFrame(body, fg_color="transparent")
        head.pack(fill="x")
        ctk.CTkLabel(head, text="RF", width=52, height=52, corner_radius=14, fg_color=C_ACCENT,
                     text_color="#FFFFFF", font=F(18, "bold")).pack(side="left")
        t = ctk.CTkFrame(head, fg_color="transparent")
        t.pack(side="left", padx=14)
        ctk.CTkLabel(t, text=APP_NAME, font=F(20, "bold"), text_color=C_TEXT, anchor="w").pack(anchor="w")
        ctk.CTkLabel(t, text=f"Versão {APP_VERSION}  ·  {APP_AUTHOR}  ·  Uso educacional", font=F(12),
                     text_color=C_MUTED, anchor="w").pack(anchor="w")

        steps = [
            ("1", "Importe a lista de alunos", "Excel com as colunas Processo, Numero, Nome_Aluno, Nome_EE, "
                                               "Email_EE (e opcionalmente Inclusivo). Só é preciso uma vez."),
            ("2", "Escolha o extrato de faltas", "No Inovar exporte o «Extrato de Faltas da Turma» em PDF, para o "
                                                 "período pretendido. É gerado um relatório por aluno."),
            ("3", "Reveja e envie", "Marque os alunos, veja/edite cada mensagem e carregue em «Enviar "
                                    "selecionados»."),
        ]
        ctk.CTkLabel(body, text="COMO USAR", font=F(11, "bold"), text_color=C_MUTED, anchor="w").pack(
            fill="x", pady=(22, 8))
        for n, title, desc in steps:
            row = ctk.CTkFrame(body, fg_color="transparent")
            row.pack(fill="x", pady=4)
            ctk.CTkLabel(row, text=n, width=24, height=24, corner_radius=12, fg_color=C_HEAD, text_color=C_ACCENT,
                         font=F(12, "bold")).pack(side="left", anchor="n")
            col = ctk.CTkFrame(row, fg_color="transparent")
            col.pack(side="left", fill="x", expand=True, padx=(10, 0))
            ctk.CTkLabel(col, text=title, font=F(13, "bold"), text_color=C_TEXT, anchor="w", height=20).pack(fill="x")
            ctk.CTkLabel(col, text=desc, font=F(12), text_color=C_MUTED, anchor="w", justify="left",
                         wraplength=440).pack(fill="x")

        ctk.CTkLabel(body, text="O RELATÓRIO", font=F(11, "bold"), text_color=C_MUTED, anchor="w").pack(
            fill="x", pady=(18, 6))
        ctk.CTkLabel(body, text="Lista as faltas injustificadas do período do extrato e, na tabela de resumo, "
                                "o total anual acumulado por disciplina, comparado com o limite definido em "
                                "«Disciplinas e limites».", font=F(12), text_color=C_MUTED, anchor="w",
                     justify="left", wraplength=500).pack(fill="x")

        keyring_txt = "Password guardada no cofre do sistema" if KEYRING_AVAILABLE else "Keyring indisponível"
        ctk.CTkLabel(body, text=f"Dados: {app_data_dir()}\n{keyring_txt}", font=F(11), text_color=C_MUTED,
                     anchor="w", justify="left", wraplength=500).pack(fill="x", pady=(16, 0))

        bar = self.footer()
        btn_primary(bar, "Fechar", self.close, width=100).pack(side="right")
        btn_secondary(bar, "Abrir pasta de dados", lambda: open_path(app_data_dir()), width=170).pack(side="left")


# ══════════════════════════════════════════════════════════════════════

def main():
    if tk.TkVersion < 8.6:
        root = tk.Tk()
        root.withdraw()
        messagebox.showerror(APP_NAME, "Esta aplicação precisa de Tcl/Tk 8.6 ou superior.\n\n"
                                       "Instale o Python a partir de python.org.")
        return
    log.info("Arranque %s %s (Python %s, Tk %s)", APP_NAME, APP_VERSION, sys.version.split()[0], tk.TkVersion)
    if IS_WIN:
        try:
            import ctypes
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("pt.varandas.relatoriosfaltas")
        except Exception:
            pass
    app = MainApp()
    app.mainloop()


if __name__ == "__main__":
    main()
