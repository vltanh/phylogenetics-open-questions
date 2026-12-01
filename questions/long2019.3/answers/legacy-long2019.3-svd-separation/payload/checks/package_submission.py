#!/usr/bin/env python3
"""Produce a deterministic source submission archive with a SHA256 manifest."""
import hashlib
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT/'submission.zip'
files = []
for path in sorted(ROOT.rglob('*')):
    rel = path.relative_to(ROOT)
    if not path.is_file() or path.is_symlink():
        continue
    if any(part in {'.lake', '__pycache__'} for part in rel.parts):
        continue
    if path.suffix in {'.zip', '.aux', '.log', '.out', '.fls', '.fdb_latexmk'}:
        continue
    files.append((rel.as_posix(), path.read_bytes()))
manifest = ''.join(hashlib.sha256(data).hexdigest()+'  '+name+'\n' for name,data in files).encode()
files.append(('SHA256SUMS', manifest))
with zipfile.ZipFile(OUT, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for name, data in files:
        entry = zipfile.ZipInfo(name, date_time=(2026,11,29,0,0,0))
        entry.external_attr = 0o100644 << 16
        entry.compress_type = zipfile.ZIP_DEFLATED
        z.writestr(entry, data)
print(f'{OUT.name}: {len(files)} entries, SHA256 {hashlib.sha256(OUT.read_bytes()).hexdigest()}')
