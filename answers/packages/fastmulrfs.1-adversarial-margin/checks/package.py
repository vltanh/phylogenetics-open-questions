#!/usr/bin/env python3
"""Build a deterministic self-contained source archive and integrity manifests."""
from pathlib import Path
import hashlib,zipfile
ROOT=Path(__file__).resolve().parents[1]
EXCLUDE={'submission.zip','submission.zip.sha256','SHA256SUMS'}
def files():
    return [p for p in sorted(ROOT.rglob('*')) if p.is_file() and p.name not in EXCLUDE
      and not any(x in {'.lake','__pycache__','.git'} for x in p.parts)
      and p.suffix not in {'.pyc','.olean','.ilean','.aux','.log','.out','.fls','.fdb_latexmk'}]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    src=files()
    (ROOT/'SHA256SUMS').write_text(''.join(f'{sha(p)}  {p.relative_to(ROOT).as_posix()}\n' for p in src))
    with zipfile.ZipFile(ROOT/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in sorted(src+[ROOT/'SHA256SUMS']):
            info=zipfile.ZipInfo('fastmulrfs.1-adversarial-margin'+'/'+p.relative_to(ROOT).as_posix(),date_time=(2000,1,1,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o644<<16
            z.writestr(info,p.read_bytes())
    digest=sha(ROOT/'submission.zip')
    (ROOT/'submission.zip.sha256').write_text(f'{digest}  submission.zip\n')
    with zipfile.ZipFile(ROOT/'submission.zip') as z:
        for p in src+[ROOT/'SHA256SUMS']:
            assert z.read('fastmulrfs.1-adversarial-margin'+'/'+p.relative_to(ROOT).as_posix())==p.read_bytes()
    print(f'package PASS: {len(src)} source files; archive sha256 {digest}')
if __name__=='__main__':main()
