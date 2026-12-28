#!/usr/bin/env python3
"""Deterministic ZIP and SHA256 manifest. Never invokes Lean."""
from pathlib import Path
from hashlib import sha256
import zipfile
ROOT=Path(__file__).resolve().parents[1]
BAD={'submission.zip','submission.zip.sha256','MANIFEST.sha256'}
SUFFIX={'.aux','.log','.out','.pyc','.fls','.fdb_latexmk'}
BAD_PARTS={'_renders','_renders-final','__pycache__','.lake','.git'}

def files():
    return sorted((f.relative_to(ROOT).as_posix(),f.read_bytes()) for f in ROOT.rglob('*')
                  if f.is_file() and f.name not in BAD and not f.name.startswith('_')
                  and f.suffix not in SUFFIX
                  and not any(x in BAD_PARTS for x in f.relative_to(ROOT).parts))

def main():
    payload=files()
    mf=''.join(sha256(b).hexdigest()+'  '+p+'\n' for p,b in payload).encode()
    (ROOT/'MANIFEST.sha256').write_bytes(mf)
    payload.append(('MANIFEST.sha256',mf))
    with zipfile.ZipFile(ROOT/'submission.zip','w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for name,data in sorted(payload):
            info=zipfile.ZipInfo(ROOT.name+'/'+name,(2026,11,30,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o100644<<16
            z.writestr(info,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    h=sha256((ROOT/'submission.zip').read_bytes()).hexdigest()
    (ROOT/'submission.zip.sha256').write_text(h+'  submission.zip\n')
    print(len(payload),'archive items; sha256',h)
if __name__=='__main__':main()
