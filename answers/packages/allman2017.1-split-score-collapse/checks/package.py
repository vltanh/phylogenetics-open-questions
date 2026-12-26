#!/usr/bin/env python3
"""Rebuild deterministic Palomar source archive and SHA256 manifests."""
from pathlib import Path
import hashlib,zipfile
ROOT=Path(__file__).resolve().parents[1]
EXCLUDE={'submission.zip','submission.sha256','MANIFEST.sha256'}

def files():
    for p in sorted(ROOT.rglob('*')):
        r=p.relative_to(ROOT)
        if not p.is_file() or p.name in EXCLUDE:continue
        if any(x in {'.lake','__pycache__'} for x in r.parts):continue
        if p.suffix in {'.pyc','.aux','.log','.out'}:continue
        yield p

def main():
    fs=list(files())
    (ROOT/'MANIFEST.sha256').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n' for p in fs))
    fs.append(ROOT/'MANIFEST.sha256')
    with zipfile.ZipFile(ROOT/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in sorted(fs):
            info=zipfile.ZipInfo(ROOT.name+'/'+p.relative_to(ROOT).as_posix(),(2026,11,29,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
            z.writestr(info,p.read_bytes())
    digest=hashlib.sha256((ROOT/'submission.zip').read_bytes()).hexdigest()
    (ROOT/'submission.sha256').write_text(digest+'  submission.zip\n')
    print('archive entries',len(fs),'sha256',digest)
if __name__=='__main__':main()
