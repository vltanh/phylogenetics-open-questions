#!/usr/bin/env python3
"""Build or byte-check the deterministic Palomar handoff archive."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import zipfile

ROOT=Path(__file__).resolve().parents[1]
EXCLUDE={'submission.zip','submission.sha256','manifest.json'}
EXCLUDE_PARTS={'.lake','__pycache__','.git'}
EXCLUDE_SUFFIX={'.pyc','.aux','.log','.out','.olean','.ilean','.o'}


def payload():
    return {str(p.relative_to(ROOT)):p.read_bytes() for p in sorted(ROOT.rglob('*'))
            if p.is_file() and p.name not in EXCLUDE and not (set(p.relative_to(ROOT).parts)&EXCLUDE_PARTS)
            and p.suffix not in EXCLUDE_SUFFIX}


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
    files=payload()
    manifest={'format':'ghost-memory-palomar-payload-v1',
              'files':[{'path':path,'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}
                       for path,data in files.items()]}
    manifest_bytes=(json.dumps(manifest,indent=2,sort_keys=True)+'\n').encode()
    files['manifest.json']=manifest_bytes
    archive=ROOT/'submission.zip'
    if args.check:
        assert (ROOT/'manifest.json').read_bytes()==manifest_bytes,'manifest stale'
        with zipfile.ZipFile(archive) as z:
            assert set(z.namelist())==set(files),'archive member set differs'
            for path,data in files.items():
                assert z.read(path)==data,'archive member differs: '+path
        expected=hashlib.sha256(archive.read_bytes()).hexdigest()+'  submission.zip\n'
        assert (ROOT/'submission.sha256').read_text()==expected,'archive checksum differs'
        print(f'archive byte verification passed: {len(files)} members')
    else:
        (ROOT/'manifest.json').write_bytes(manifest_bytes)
        with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
            for path,data in files.items():
                info=zipfile.ZipInfo(path,(1980,1,1,0,0,0))
                info.compress_type=zipfile.ZIP_DEFLATED;info.create_system=3
                info.external_attr=0o644<<16
                z.writestr(info,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
        digest=hashlib.sha256(archive.read_bytes()).hexdigest()
        (ROOT/'submission.sha256').write_text(digest+'  submission.zip\n')
        print(f'built {len(files)} members, SHA-256 {digest}')

if __name__=='__main__':main()
