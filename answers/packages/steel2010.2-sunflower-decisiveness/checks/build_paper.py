#!/usr/bin/env python3
"""Rebuild the paper PDF and resolve references; requires pdfLaTeX."""
from pathlib import Path
import subprocess

DOCS = Path(__file__).resolve().parent.parent / 'docs'
for _ in range(2):
    result = subprocess.run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error', 'paper.tex'],
                            cwd=DOCS, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        print(result.stdout)
        raise SystemExit(result.returncode)
log = (DOCS / 'paper.log').read_text()
for marker in ('Overfull', 'undefined references', 'undefined on input', 'LaTeX Error'):
    if marker in log:
        raise SystemExit(f'Inspect paper.log: {marker}')
print('Built docs/paper.pdf; no overfull boxes or unresolved references.')
