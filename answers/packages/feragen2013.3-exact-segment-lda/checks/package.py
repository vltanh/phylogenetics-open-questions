#!/usr/bin/env python3
"""Build a deterministic complete source/PDF submission snapshot."""
from pathlib import Path
import hashlib,io,tarfile,gzip
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'submission'; OUT.mkdir(exist_ok=True)
excluded={'.git','.lake','__pycache__','submission'}
exts={'.aux','.log','.out','.fls','.fdb_latexmk','.pyc'}
files=sorted(p for p in ROOT.rglob('*') if p.is_file()
  and not any(part in excluded for part in p.relative_to(ROOT).parts)
  and p.suffix not in exts)
manifest=''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n' for p in files)
(OUT/'SHA256SUMS').write_text(manifest)
files.append(OUT/'SHA256SUMS')
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w',format=tarfile.PAX_FORMAT) as tar:
 for p in files:
  data=p.read_bytes(); info=tarfile.TarInfo(ROOT.name+'/'+p.relative_to(ROOT).as_posix())
  info.size=len(data); info.mode=0o644; info.uid=info.gid=0; info.uname=info.gname=''; info.mtime=0
  tar.addfile(info,io.BytesIO(data))
archive=OUT/'palomar-package.tar.gz'
with archive.open('wb') as f:
 with gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0) as g: g.write(buf.getvalue())
sha=hashlib.sha256(archive.read_bytes()).hexdigest()
(OUT/'ARCHIVE.sha256').write_text(sha+'  '+archive.name+'\n')
with tarfile.open(archive,'r:gz') as tar:
 assert len(tar.getmembers())==len(files)
 for p in files:
  data=tar.extractfile(ROOT.name+'/'+p.relative_to(ROOT).as_posix()).read()
  assert data==p.read_bytes()
print('archive files:',len(files))
print('archive SHA-256:',sha)
