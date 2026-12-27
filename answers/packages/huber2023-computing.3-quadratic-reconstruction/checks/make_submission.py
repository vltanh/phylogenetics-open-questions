#!/usr/bin/env python3
"""Reproducible complete source bundle and SHA256 manifest; no Lean execution."""
from pathlib import Path
import hashlib
import zipfile

root = Path(__file__).resolve().parents[1]
out = root / 'submission'
out.mkdir(exist_ok=True)
excluded_suffixes = {'.pyc', '.aux', '.log', '.out', '.toc'}
files = sorted(p for p in root.rglob('*') if p.is_file()
    and not any(part in {'submission', '__pycache__', '.lake'} for part in p.relative_to(root).parts)
    and p.suffix not in excluded_suffixes)
manifest = out / 'SHA256SUMS'
manifest.write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '
    +p.relative_to(root).as_posix()+'\n' for p in files))
with zipfile.ZipFile(out / 'palomar-submission.zip', 'w', compression=zipfile.ZIP_DEFLATED) as bundle:
    for p in files + [manifest]:
        info = zipfile.ZipInfo(root.name+'/'+p.relative_to(root).as_posix(), (2026,11,29,0,0,0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        bundle.writestr(info, p.read_bytes())
print('Wrote', len(files), 'source artifacts plus manifest to', out / 'palomar-submission.zip')
