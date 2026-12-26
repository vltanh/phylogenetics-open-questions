#!/usr/bin/env python3
"""Deterministic payload manifest and zip builder/verifier."""
import argparse
import hashlib
import io
from pathlib import Path
import zipfile
ROOT=Path(__file__).resolve().parents[1]
OMIT={'submission.zip','submission.zip.sha256','MANIFEST.sha256'}
SUFFIXES={'.aux','.log','.out','.fls','.fdb_latexmk','.pyc'}

def payload():
    return {p.relative_to(ROOT).as_posix():p.read_bytes()
            for p in sorted(ROOT.rglob('*')) if p.is_file()
            and p.name not in OMIT and p.suffix not in SUFFIXES
            and '__pycache__' not in p.parts and '.lake' not in p.parts and '.git' not in p.parts}

def make():
    data=payload()
    manifest=''.join(hashlib.sha256(content).hexdigest()+'  '+name+'\n' for name,content in sorted(data.items())).encode()
    data['MANIFEST.sha256']=manifest
    stream=io.BytesIO()
    with zipfile.ZipFile(stream,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as archive:
        for name,content in sorted(data.items()):
            info=zipfile.ZipInfo(name,(2020,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o100644<<16;info.create_system=3
            archive.writestr(info,content,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    content=stream.getvalue()
    checksum=hashlib.sha256(content).hexdigest()+'  submission.zip\n'
    return manifest,content,checksum

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--verify',action='store_true');args=parser.parse_args()
    manifest,archive,checksum=make()
    expected={'MANIFEST.sha256':manifest,'submission.zip':archive,'submission.zip.sha256':checksum.encode()}
    for name,content in expected.items():
        if args.verify: assert (ROOT/name).read_bytes()==content,name
        else: (ROOT/name).write_bytes(content)
    print(('Verified' if args.verify else 'Created')+' '+str(len(payload()))+' payload files; '+checksum.strip())
