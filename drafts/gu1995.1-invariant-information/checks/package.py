#!/usr/bin/env python3
"""Build or verify a deterministic submission ZIP and payload manifest."""
from pathlib import Path
import hashlib,io,sys,zipfile
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'submission';OUT.mkdir(exist_ok=True)
ARCH=OUT/'gu1995.1-invariant-information.zip';HASH=OUT/(ARCH.name+'.sha256');MAN=OUT/'MANIFEST.sha256'
def included(p):
    rel=p.relative_to(ROOT)
    return p.is_file() and p not in [ARCH,HASH,MAN] and not any(q in {'__pycache__','.lake','.git'} for q in rel.parts) and p.suffix not in {'.pyc','.aux','.out','.log'}
files=sorted(p for p in ROOT.rglob('*') if included(p))
manifest=''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n' for p in files)
buffer=io.BytesIO()
with zipfile.ZipFile(buffer,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    data={p.relative_to(ROOT).as_posix():p.read_bytes() for p in files}
    data['submission/MANIFEST.sha256']=manifest.encode()
    for name in sorted(data):
        info=zipfile.ZipInfo(ROOT.name+'/'+name,date_time=(2026,11,29,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
        z.writestr(info,data[name],compresslevel=9)
blob=buffer.getvalue();checksum=hashlib.sha256(blob).hexdigest()+'  '+ARCH.name+'\n'
if '--check' in sys.argv:
    assert MAN.read_text()==manifest,'payload manifest differs'
    assert ARCH.read_bytes()==blob,'archive is not the deterministic current payload'
    assert HASH.read_text()==checksum,'outer checksum differs'
    print('PASS: deterministic archive, every payload hash, and outer checksum')
else:
    MAN.write_text(manifest);ARCH.write_bytes(blob);HASH.write_text(checksum)
    print(f'Wrote {len(data)} entries; SHA-256 {checksum.split()[0]}')
