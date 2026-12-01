#!/usr/bin/env python3
"""Deterministic standalone archive, per-file manifest and archive hash."""
from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import hashlib
B=Path(__file__).resolve().parents[1]
EXCLUDED={'submission.zip','submission.sha256','MANIFEST.sha256'}
SUFFIXES={'.aux','.log','.out','.pyc'}
files=sorted(p for p in B.rglob('*') if p.is_file() and p.name not in EXCLUDED and p.suffix not in SUFFIXES and '__pycache__' not in p.parts and '.lake' not in p.parts)
manifest=''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(B).as_posix()+'\n' for p in files)
(B/'MANIFEST.sha256').write_text(manifest)
files.append(B/'MANIFEST.sha256')
with ZipFile(B/'submission.zip','w',compression=ZIP_DEFLATED,compresslevel=9) as z:
    for p in sorted(files):
        info=ZipInfo(p.relative_to(B).as_posix(),date_time=(2026,11,29,0,0,0));info.compress_type=ZIP_DEFLATED;info.external_attr=0o644<<16
        z.writestr(info,p.read_bytes())
with ZipFile(B/'submission.zip') as z:
    assert z.testzip() is None
    for p in files:assert z.read(p.relative_to(B).as_posix())==p.read_bytes()
digest=hashlib.sha256((B/'submission.zip').read_bytes()).hexdigest()
(B/'submission.sha256').write_text(digest+'  submission.zip\n')
print({'archive_entries':len(files),'sha256':digest})
