#!/usr/bin/env python3
"""Create or check a deterministic, self-contained source submission archive."""
import argparse
import hashlib
import io
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SKIP = {'submission.zip','submission.zip.sha256','MANIFEST.sha256'}
SUFFIXES = {'.aux','.log','.out','.toc','.synctex.gz','.pyc'}


def source_files():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and not any(x in {'.lake','.git','__pycache__'} for x in p.relative_to(ROOT).parts)
                  and p.name not in SKIP and p.suffix not in SUFFIXES)


def digest(data): return hashlib.sha256(data).hexdigest()


def build():
    entries = {str(p.relative_to(ROOT)):p.read_bytes() for p in source_files()}
    manifest = ''.join(f'{digest(data)}  {name}\n' for name,data in entries.items()).encode()
    entries['MANIFEST.sha256'] = manifest
    stream = io.BytesIO()
    with zipfile.ZipFile(stream,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for name,data in sorted(entries.items()):
            info = zipfile.ZipInfo('smirnov2020.2-guide-degradation'+'/'+name,(1980,1,1,0,0,0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info,data)
    archive = stream.getvalue()
    checksum = f'{digest(archive)}  submission.zip\n'.encode()
    return manifest,archive,checksum,len(entries)


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    manifest,archive,checksum,_=build()
    outputs={'MANIFEST.sha256':manifest,'submission.zip':archive,'submission.zip.sha256':checksum}
    for name,data in outputs.items():
        if args.check: assert (ROOT/name).read_bytes()==data, 'Stale '+name
        else: (ROOT/name).write_bytes(data)
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        assert z.testzip() is None
        for line in manifest.decode().splitlines():
            h,name=line.split('  ',1)
            assert digest(z.read('smirnov2020.2-guide-degradation'+'/'+name))==h
    print('Distribution checked.' if args.check else 'Distribution written.')


if __name__=='__main__':main()
