#!/usr/bin/env python3
"""Reproducible source ZIP and exact byte/hash verification."""
from pathlib import Path
import argparse
import hashlib
import zipfile

ROOT=Path(__file__).resolve().parents[1]
OMIT={'submission.zip','SHA256SUMS','SUBMISSION_SHA256'}
SUFFIX_OMIT={'.aux','.log','.out','.fls','.fdb_latexmk','.pyc'}


def payload():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and p.name not in OMIT and p.suffix not in SUFFIX_OMIT
                  and not ({'__pycache__','.lake'}&set(p.parts)))


def digest(data):return hashlib.sha256(data).hexdigest()


def manifest():
    return ''.join(f'{digest(p.read_bytes())}  {p.relative_to(ROOT).as_posix()}\n' for p in payload())


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    archive=ROOT/'submission.zip';sums=ROOT/'SHA256SUMS'
    if args.check:
        assert sums.read_text()==manifest(),'source hashes differ'
        files=payload()+[sums]
        expected={ROOT.name+'/'+p.relative_to(ROOT).as_posix():p.read_bytes() for p in files}
        with zipfile.ZipFile(archive) as z:
            assert set(z.namelist())==set(expected),'archive membership differs'
            for name,data in expected.items():assert z.read(name)==data,name
        assert (ROOT/'SUBMISSION_SHA256').read_text()==digest(archive.read_bytes())+'  submission.zip\n'
        print(f'Archive verified: {len(files)} files; every byte and SHA-256 matches.')
    else:
        sums.write_text(manifest())
        files=payload()+[sums]
        with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
            for p in sorted(files):
                info=zipfile.ZipInfo(ROOT.name+'/'+p.relative_to(ROOT).as_posix(),(2026,11,29,0,0,0))
                info.compress_type=zipfile.ZIP_DEFLATED
                info.external_attr=0o100644<<16
                z.writestr(info,p.read_bytes())
        (ROOT/'SUBMISSION_SHA256').write_text(digest(archive.read_bytes())+'  submission.zip\n')
        print(f'Archive written: {len(files)} files.')

if __name__=='__main__':main()
