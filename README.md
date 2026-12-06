# Relatórios de Faltas (v4.0)

> **EN** — Cross-platform desktop application (macOS & Windows) for Portuguese homeroom teachers (*Diretores de Turma*). It parses class attendance extracts exported as PDF from **Inovar**, generates clean per-student PDF reports, tracks alert thresholds per subject (including *PEI* / Inclusive Education students), keeps a local SQLite audit trail, and emails guardians via SMTP using the OS secure credential store.
>
> **PT** — Aplicação desktop multiplataforma (macOS e Windows) para Diretores de Turma. Lê o *Extrato de Faltas da Turma* (PDF exportado do **Inovar**), gera relatórios individuais em PDF prontos a enviar, monitoriza limites por disciplina (incluindo alunos com PEI), regista o histórico em SQLite local e envia comunicações aos Encarregados de Educação por SMTP com credenciais guardadas de forma segura no cofre do sistema.

## Key Features / Funcionalidades Principais

- **Inovar PDF Parser (`pdfplumber`)** — Extracts class metadata, students, subjects, justified/unjustified absences, and dates automatically.
- **Individual PDF Reports (`ReportLab`)** — Produces crisp A4 reports with per-subject status indicators, thresholds, and clean typography.
- **Tiered Alert Templates & PEI Support** — Automatically classifies severity levels and adapts editable message templates per alert level and Inclusive Education (*PEI*) status.
- **Excel Roster Import & Local Database (`openpyxl` + `SQLite`)** — Imports student & guardian contact lists, manages per-subject limits, and logs sent reports locally.
- **Secure Email Dispatch (`smtplib` + `keyring` + `certifi`)** — Presets for Outlook/Hotmail, Microsoft 365, and Gmail (App Passwords), storing credentials in macOS Keychain / Windows Credential Manager rather than plain text.
- **Modern Cross-Platform GUI (`CustomTkinter`)** — Guided workflow from PDF import to preview and batch sending.

## Quick Start / Execução Local

```bash
python3 -m venv .venv
source .venv/bin/activate  # Windows: .venv\Scripts\activate
pip install -r requirements.txt
python3 relatorios_faltas.py
```

## Privacy / Privacidade

All student records, guardian emails, generated PDFs, and SQLite history remain **100% local** on the user's machine (`app_data_dir()`). No external backend or telemetry is used.

## License / Licença

MIT © 2026 João Varandas
