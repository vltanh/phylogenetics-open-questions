#!/usr/bin/env python3
"""Build a deterministic, source-complete Palomar review archive and SHA-256 manifest."""
from pathlib import Path
import gzip
import hashlib
import io
import json
import tarfile

ROOT=Path(__file__).resolve().parents[1]
skip={'submission.tar.gz','checks/submission.sha256','checks/submission-manifest.json'}
temporary={'.aux','.log','.out','.fls','.fdb_latexmk','.pyc'}
files=[]
for p in ROOT.rglob('*'):
    if not p.is_file():
        continue
    rel=p.relative_to(ROOT).as_posix()
    if rel in skip or '.lake' in p.parts or '__pycache__' in p.parts or p.suffix in temporary:
        continue
    files.append((rel,p.read_bytes()))
manifest={name:hashlib.sha256(data).hexdigest() for name,data in sorted(files)}
manifest_data=(json.dumps({'format':1,'sha256':manifest},indent=2)+'\n').encode()
(ROOT/'checks/submission-manifest.json').write_bytes(manifest_data)
files.append(('checks/submission-manifest.json',manifest_data))
raw=io.BytesIO()
with tarfile.open(fileobj=raw,mode='w',format=tarfile.PAX_FORMAT) as tar:
    for name,data in sorted(files):
        info=tarfile.TarInfo(ROOT.name+'/'+name)
        info.size=len(data);info.mtime=0;info.mode=0o644;info.uid=info.gid=0
        tar.addfile(info,io.BytesIO(data))
archive=gzip.compress(raw.getvalue(),compresslevel=9,mtime=0)
(ROOT/'submission.tar.gz').write_bytes(archive)
digest=hashlib.sha256(archive).hexdigest()
(ROOT/'checks/submission.sha256').write_text(digest+'  submission.tar.gz\n')
with tarfile.open(fileobj=io.BytesIO(archive),mode='r:gz') as tar:
    for name,expected in manifest.items():
        actual=tar.extractfile(ROOT.name+'/'+name).read()
        assert hashlib.sha256(actual).hexdigest()==expected
print(json.dumps({'files':len(files),'archive_bytes':len(archive),'sha256':digest},indent=2))
