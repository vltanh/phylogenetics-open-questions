#!/usr/bin/env python3
"""Create or verify a deterministic, self-contained Palomar source archive.

The integration and historical Git coordinates are in PALOMAR.json alongside this archive.
They are external to its payload to avoid a self-referential commit/hash.
"""
from __future__ import annotations
import argparse
import hashlib
import io
import json
from pathlib import Path
import stat
import zipfile

EXCLUDED_NAMES = {
    'palomar-submission.zip', 'palomar-submission.zip.sha256',
    'PAYLOAD.sha256', 'PALOMAR.json',
}
EXCLUDED_DIRS = {'.git', '.lake', '__pycache__', 'tmp', '.pytest_cache'}
TEMP_SUFFIXES = ('.aux', '.log', '.out', '.toc', '.fls', '.fdb_latexmk', '.synctex.gz', '.pyc')


def payload(root: Path):
    result=[]
    for path in sorted(root.rglob('*')):
        relative=path.relative_to(root)
        if any(part in EXCLUDED_DIRS for part in relative.parts):
            continue
        if path.is_symlink():
            raise ValueError(f'Symlink not permitted: {relative}')
        if not path.is_file() or relative.name in EXCLUDED_NAMES:
            continue
        if relative.name.endswith(TEMP_SUFFIXES):
            continue
        result.append(path)
    return result


def build(root: Path):
    paths=payload(root)
    if not (root/'LICENSE').is_file():
        raise ValueError('A standalone root LICENSE is required')
    manifest=''.join(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root).as_posix()}\n'
                     for p in paths)
    buf=io.BytesIO()
    with zipfile.ZipFile(buf,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in paths:
            entry=zipfile.ZipInfo(p.relative_to(root).as_posix(),(1980,1,1,0,0,0))
            entry.create_system=3
            entry.external_attr=(stat.S_IFREG|0o644)<<16
            entry.compress_type=zipfile.ZIP_DEFLATED
            z.writestr(entry,p.read_bytes(),compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
        entry=zipfile.ZipInfo('PAYLOAD.sha256',(1980,1,1,0,0,0))
        entry.create_system=3
        entry.external_attr=(stat.S_IFREG|0o644)<<16
        entry.compress_type=zipfile.ZIP_DEFLATED
        z.writestr(entry,manifest.encode(),compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    return paths,manifest,buf.getvalue()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--list',action='store_true')
    parser.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[1])
    args=parser.parse_args()
    root=args.root.resolve()
    if args.list:
        print(json.dumps([str(p.relative_to(root)) for p in payload(root)]))
        return
    paths,manifest,data=build(root)
    digest=hashlib.sha256(data).hexdigest()
    expected={'PAYLOAD.sha256':manifest.encode(),
              'palomar-submission.zip':data,
              'palomar-submission.zip.sha256':f'{digest}  palomar-submission.zip\n'.encode()}
    if args.check:
        for name,contents in expected.items():
            if (root/name).read_bytes()!=contents:
                raise ValueError(f'Archive or manifest is stale: {name}')
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            assert z.testzip() is None
            for p in paths:
                assert z.read(p.relative_to(root).as_posix())==p.read_bytes()
    else:
        for name,contents in expected.items():
            (root/name).write_bytes(contents)
    print(json.dumps({'payload_files':len(paths),'archive_bytes':len(data),
                      'sha256':digest,'status':'verified' if args.check else 'created'}))


if __name__=='__main__':
    main()
