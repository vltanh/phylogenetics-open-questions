#!/usr/bin/env python3
"""Deterministic source archive and SHA-256 manifest."""
from pathlib import Path
from hashlib import sha256
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDE = {'submission.zip','submission.zip.sha256','MANIFEST.sha256'}
SUFFIXES = {'.aux','.log','.out','.pyc'}
files = [p for p in ROOT.rglob('*') if p.is_file()
         and p.name not in EXCLUDE and p.suffix not in SUFFIXES
         and not any(x in {'.lake','__pycache__','.git'} for x in p.relative_to(ROOT).parts)]
files.sort(key=lambda p: p.relative_to(ROOT).as_posix())
manifest = ''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n' for p in files)
(ROOT/'MANIFEST.sha256').write_text(manifest)
files.append(ROOT/'MANIFEST.sha256')
archive = ROOT/'submission.zip'
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in files:
        name = ROOT.name + '/' + p.relative_to(ROOT).as_posix()
        info=zipfile.ZipInfo(name,date_time=(2026,11,29,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED
        info.external_attr=(0o100644 << 16)
        z.writestr(info,p.read_bytes())
digest=sha256(archive.read_bytes()).hexdigest()
(ROOT/'submission.zip.sha256').write_text(digest+'  submission.zip\n')
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    for p in files:
        assert z.read(ROOT.name+'/'+p.relative_to(ROOT).as_posix()) == p.read_bytes()
print(f'{len(files)} files, {archive.stat().st_size} bytes, SHA-256 {digest}')
