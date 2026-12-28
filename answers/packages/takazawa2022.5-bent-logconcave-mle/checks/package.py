#!/usr/bin/env python3
"""Deterministic one-question archive, manifest, and verification."""
from pathlib import Path
import argparse
import hashlib
import io
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {'submission.zip', 'submission.sha256', 'SHA256SUMS'}


def files():
    return [p for p in sorted(ROOT.rglob('*')) if p.is_file()
            and p.name not in EXCLUDED and '__pycache__' not in p.parts and '.lake' not in p.parts and '.git' not in p.parts
            and p.suffix not in {'.pyc', '.aux', '.log', '.out', '.toc', '.fls', '.fdb_latexmk'}]


def products():
    paths = files()
    manifest = ''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n' for p in paths)
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in paths:
            info = zipfile.ZipInfo(ROOT.name+'/'+p.relative_to(ROOT).as_posix(), (1980,1,1,0,0,0))
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            z.writestr(info, p.read_bytes())
        info = zipfile.ZipInfo(ROOT.name+'/SHA256SUMS', (1980,1,1,0,0,0))
        info.external_attr = 0o100644 << 16
        info.compress_type = zipfile.ZIP_DEFLATED
        z.writestr(info, manifest.encode())
    archive = buffer.getvalue()
    sha = hashlib.sha256(archive).hexdigest()+'  submission.zip\n'
    return {'SHA256SUMS':manifest.encode(), 'submission.zip':archive, 'submission.sha256':sha.encode()}


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--check', action='store_true')
    args=p.parse_args()
    data=products()
    for name,content in data.items():
        path=ROOT/name
        if args.check:
            assert path.read_bytes()==content, 'stale artifact: '+name
        else:
            path.write_bytes(content)
    with zipfile.ZipFile(ROOT/'submission.zip') as z:
        assert z.testzip() is None
        count=len(z.infolist())
    print(('verified' if args.check else 'created')+' deterministic archive: '+str(count)+' entries; '+data['submission.sha256'].decode().strip())

if __name__=='__main__':
    main()
