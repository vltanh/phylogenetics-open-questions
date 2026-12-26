#!/usr/bin/env python3
"""Create a deterministic, complete question/submission archive."""
from pathlib import Path
import hashlib, zipfile
ROOT=Path(__file__).resolve().parents[1]
EXCLUDE={'submission.zip','submission.zip.sha256','MANIFEST.sha256'}
def included(p):
    rel=p.relative_to(ROOT)
    return p.is_file() and p.name not in EXCLUDE and not any(x in {'.lake','__pycache__','.git'} for x in rel.parts) and p.suffix not in {'.pyc','.aux','.log','.out','.fls','.fdb_latexmk'}
files=sorted((p for p in ROOT.rglob('*') if included(p)),key=lambda p:p.relative_to(ROOT).as_posix())
manifest=''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n' for p in files)
(ROOT/'MANIFEST.sha256').write_text(manifest)
archive=ROOT/'submission.zip'
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in files+[ROOT/'MANIFEST.sha256']:
        info=zipfile.ZipInfo(p.relative_to(ROOT).as_posix(),date_time=(2026,11,29,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o644<<16
        z.writestr(info,p.read_bytes())
sha=hashlib.sha256(archive.read_bytes()).hexdigest()
(ROOT/'submission.zip.sha256').write_text(sha+'  submission.zip\n')
print(f'{len(files)+1} files; {archive.stat().st_size} bytes; SHA256 {sha}')
