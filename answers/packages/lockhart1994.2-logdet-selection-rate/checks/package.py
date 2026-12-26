#!/usr/bin/env python3
"""Create or verify a deterministic standalone submission ZIP."""
import argparse
import hashlib
from io import BytesIO
from pathlib import Path
import zipfile

ROOT=Path(__file__).resolve().parents[1]
OMIT={'submission.zip','submission.sha256','MANIFEST.sha256'}
SUFFIXES={'.aux','.log','.out','.fls','.fdb_latexmk','.pyc'}


def packaged_files():
    files={}
    for p in sorted(ROOT.rglob('*')):
        relative=p.relative_to(ROOT)
        if not p.is_file() or p.name in OMIT or p.suffix in SUFFIXES: continue
        if any(part in {'.lake','__pycache__','.git'} for part in relative.parts): continue
        files[relative.as_posix()]=p.read_bytes()
    manifest=''.join(hashlib.sha256(b).hexdigest()+'  '+name+'\n' for name,b in files.items()).encode()
    files['MANIFEST.sha256']=manifest
    out=BytesIO()
    with zipfile.ZipFile(out,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for name,b in sorted(files.items()):
            info=zipfile.ZipInfo(ROOT.name+'/'+name,(1980,1,1,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o644<<16
            z.writestr(info,b)
    archive=out.getvalue()
    checksum=(hashlib.sha256(archive).hexdigest()+'  submission.zip\n').encode()
    return {'MANIFEST.sha256':manifest,'submission.zip':archive,'submission.sha256':checksum},len(files)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    outputs,count=packaged_files()
    for name,b in outputs.items():
        path=ROOT/name
        if args.check:
            if not path.exists() or path.read_bytes()!=b: raise SystemExit(f'archive mismatch: {name}')
        else: path.write_bytes(b)
    print(f'{"Verified" if args.check else "Created"} deterministic archive with {count} files.')


if __name__=='__main__': main()
