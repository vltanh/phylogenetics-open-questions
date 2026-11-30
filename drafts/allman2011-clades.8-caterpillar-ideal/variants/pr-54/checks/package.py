#!/usr/bin/env python3
"""Build or check the deterministic source archive prepared for Palomar review."""
from pathlib import Path
import argparse,hashlib,zipfile
ROOT=Path(__file__).resolve().parents[1]
SKIP={'submission.zip','submission.zip.sha256','MANIFEST.sha256'}

def digest(data):return hashlib.sha256(data).hexdigest()
def sources():
    files={}
    for p in sorted(ROOT.rglob('*')):
        rel=p.relative_to(ROOT)
        if not p.is_file() or p.name in SKIP:continue
        if any(x in {'.lake','__pycache__','.git'} for x in rel.parts):continue
        if p.suffix in {'.aux','.log','.out','.toc','.pyc','.fls','.fdb_latexmk'}:continue
        files[rel.as_posix()]=p.read_bytes()
    return files

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');a=ap.parse_args()
    files=sources();manifest=''.join(f'{digest(data)}  {name}\n' for name,data in files.items()).encode()
    files['MANIFEST.sha256']=manifest
    archive=ROOT/'submission.zip';sha=ROOT/'submission.zip.sha256'
    if not a.check:
        (ROOT/'MANIFEST.sha256').write_bytes(manifest)
        with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
            for name,data in sorted(files.items()):
                info=zipfile.ZipInfo(name,(2000,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED
                info.external_attr=0o100644<<16;z.writestr(info,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
        sha.write_text(digest(archive.read_bytes())+'  submission.zip\n')
    assert (ROOT/'MANIFEST.sha256').read_bytes()==manifest,'source manifest is stale'
    assert sha.read_text().split()[0]==digest(archive.read_bytes()),'archive checksum differs'
    with zipfile.ZipFile(archive) as z:
        assert set(z.namelist())==set(files),'archive entries differ from sources'
        for name,data in files.items():assert z.read(name)==data,name
    print(f'PASS: {len(files)-1} source files, manifest and archive bytes; SHA-256 {digest(archive.read_bytes())}')

if __name__=='__main__':main()
