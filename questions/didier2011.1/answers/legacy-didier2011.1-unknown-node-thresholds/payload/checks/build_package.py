#!/usr/bin/env python3
"""Build a deterministic submission archive; no external submission is performed."""
from pathlib import Path
import gzip,hashlib,io,tarfile
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'palomar-submission.tar.gz'

def include(p):
    r=p.relative_to(ROOT)
    return (p.is_file() and p!=OUT and p.name!='SHA256SUMS' and
        not any(x in {'.lake','__pycache__'} for x in r.parts) and
        p.suffix not in {'.aux','.log','.out','.toc','.pyc','.fls','.fdb_latexmk','.synctex'} and
        not p.name.startswith('preview-') and not p.name.endswith('.synctex.gz'))

paths=sorted((p for p in ROOT.rglob('*') if include(p)),key=lambda p:str(p.relative_to(ROOT)))
(ROOT/'SHA256SUMS').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(ROOT))+'\n' for p in paths))
paths.append(ROOT/'SHA256SUMS'); paths.sort(key=lambda p:str(p.relative_to(ROOT)))
with OUT.open('wb') as raw:
    with gzip.GzipFile(filename='',mode='wb',fileobj=raw,mtime=0) as zipped:
        with tarfile.open(mode='w',fileobj=zipped,format=tarfile.PAX_FORMAT) as tar:
            for p in paths:
                data=p.read_bytes(); info=tarfile.TarInfo(ROOT.name+'/'+str(p.relative_to(ROOT)))
                info.size=len(data); info.mode=0o644; info.mtime=0;info.uid=0;info.gid=0
                tar.addfile(info,io.BytesIO(data))
print(str(OUT))
print('sha256 '+hashlib.sha256(OUT.read_bytes()).hexdigest())
print(str(len(paths))+' files')
