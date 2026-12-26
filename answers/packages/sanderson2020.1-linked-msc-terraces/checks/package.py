#!/usr/bin/env python3
"""Reproducible source package and SHA-256 manifest; no Lean compilation."""
from pathlib import Path
import hashlib
import zipfile

ROOT=Path(__file__).resolve().parents[1]
EXCLUDED={'submission.zip','submission.zip.sha256','SHA256SUMS'}
files=[p for p in sorted(ROOT.rglob('*')) if p.is_file()
       and p.name not in EXCLUDED and '__pycache__' not in p.parts
       and '.lake' not in p.parts and p.suffix not in {'.aux','.log','.out','.pyc','.toc'}]
manifest=''.join(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n' for p in files)
(ROOT/'SHA256SUMS').write_text(manifest)
files.append(ROOT/'SHA256SUMS')
with zipfile.ZipFile(ROOT/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in sorted(files):
        info=zipfile.ZipInfo(p.relative_to(ROOT).as_posix(),date_time=(2000,1,1,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
        z.writestr(info,p.read_bytes())
with zipfile.ZipFile(ROOT/'submission.zip') as z:
    assert z.testzip() is None
    for p in files:assert z.read(p.relative_to(ROOT).as_posix())==p.read_bytes()
digest=hashlib.sha256((ROOT/'submission.zip').read_bytes()).hexdigest()
(ROOT/'submission.zip.sha256').write_text(digest+'  submission.zip\n')
print(f'{len(files)} archive files; every member and source hash verified; sha256 {digest}')
