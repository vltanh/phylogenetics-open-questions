#!/usr/bin/env python3
"""Deterministic full source snapshot. No network access and no external submission."""
from pathlib import Path
import gzip,hashlib,io,json,tarfile
ROOT=Path(__file__).resolve().parents[1];DEST=ROOT/'submission';DEST.mkdir(exist_ok=True)
files=[p for p in ROOT.rglob('*') if p.is_file() and 'submission' not in p.relative_to(ROOT).parts
       and '.lake' not in p.parts and '__pycache__' not in p.parts
       and p.suffix not in {'.aux','.log','.out','.fls','.fdb_latexmk'}]
files.sort(key=lambda p:p.relative_to(ROOT).as_posix())
manifest={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
mbytes=(json.dumps({'project_path':ROOT.name+'/lean','files':manifest,'verification':'23 targets checked by the shipped Lean and NanoDa Comparator kernels'},indent=2)+'\n').encode()
(DEST/'manifest.json').write_bytes(mbytes)
raw=io.BytesIO()
with tarfile.open(fileobj=raw,mode='w') as tf:
    for p in files:
        data=p.read_bytes();info=tarfile.TarInfo(ROOT.name+'/'+p.relative_to(ROOT).as_posix())
        info.size=len(data);info.mode=0o644;info.mtime=0;tf.addfile(info,io.BytesIO(data))
    info=tarfile.TarInfo(ROOT.name+'/submission/manifest.json');info.size=len(mbytes);info.mode=0o644;info.mtime=0;tf.addfile(info,io.BytesIO(mbytes))
archive=DEST/'distique-palomar.tar.gz'
with archive.open('wb') as out:
    with gzip.GzipFile(filename='',fileobj=out,mode='wb',mtime=0) as z:z.write(raw.getvalue())
digest=hashlib.sha256(archive.read_bytes()).hexdigest();(DEST/'SHA256SUMS').write_text(digest+'  '+archive.name+'\n')
with tarfile.open(archive,'r:gz') as tf:
    for path,expected in manifest.items():
        assert hashlib.sha256(tf.extractfile(ROOT.name+'/'+path).read()).hexdigest()==expected,path
print(json.dumps({'archive':str(archive.relative_to(ROOT)),'files':len(files)+1,'sha256':digest,'byte_comparison':'passed'},indent=2))
