#!/usr/bin/env python3
"""Reproducible Palomar source bundle plus per-file SHA-256 manifest."""
from pathlib import Path
import gzip, hashlib, io, tarfile
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'submission'; OUT.mkdir(exist_ok=True)
excluded={'.aux','.log','.out','.pyc','.toc','.synctex.gz'}
files=sorted(p for p in ROOT.rglob('*') if p.is_file() and
             'submission' not in p.relative_to(ROOT).parts and
             '__pycache__' not in p.parts and '.lake' not in p.parts and
             p.suffix not in excluded)
lines=[hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix() for p in files]
(OUT/'SHA256SUMS').write_text('\n'.join(lines)+'\n')
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w',format=tarfile.PAX_FORMAT) as archive:
 for p in files+[OUT/'SHA256SUMS']:
  data=p.read_bytes(); info=tarfile.TarInfo(ROOT.name+'/'+p.relative_to(ROOT).as_posix())
  info.size=len(data);info.mtime=0;info.uid=info.gid=0;info.uname=info.gname='';info.mode=0o644
  archive.addfile(info,io.BytesIO(data))
compressed=gzip.compress(buf.getvalue(),mtime=0)
archive=OUT/'palomar-submission.tar.gz';archive.write_bytes(compressed)
digest=hashlib.sha256(compressed).hexdigest()
(OUT/'ARCHIVE.sha256').write_text(digest+'  palomar-submission.tar.gz\n')
print(f'Packaged {len(files)} source files; archive SHA-256 {digest}')
