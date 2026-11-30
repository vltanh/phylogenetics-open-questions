#!/usr/bin/env python3
"""Build/check a deterministic source archive and SHA-256 manifests; no Lean execution."""
import argparse
import hashlib
import io
from pathlib import Path
import zipfile

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'submission'
BUNDLE=OUT/'spin.3-sbd-mixture-span.zip'
MANIFEST=OUT/'MANIFEST.sha256'
ARCHIVE_HASH=OUT/'ARCHIVE.sha256'


def digest(data):
    return hashlib.sha256(data).hexdigest()

def payload():
    files=[]
    for p in sorted(ROOT.rglob('*')):
        if not p.is_file() or p in (BUNDLE,MANIFEST,ARCHIVE_HASH):
            continue
        rel=p.relative_to(ROOT)
        if any(part in ('.git','.lake','__pycache__') for part in rel.parts):
            continue
        if p.suffix in ('.aux','.log','.out','.olean','.ilean','.pyc','.trace'):
            continue
        files.append((rel.as_posix(),p.read_bytes()))
    return files

def expected():
    files=payload()
    manifest=''.join(f'{digest(data)}  {name}\n' for name,data in files).encode()
    buffer=io.BytesIO()
    with zipfile.ZipFile(buffer,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for name,data in files+[('submission/MANIFEST.sha256',manifest)]:
            info=zipfile.ZipInfo('spin.3-sbd-mixture-span/'+name,(2026,11,29,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o100644 << 16
            z.writestr(info,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    archive=buffer.getvalue()
    return manifest,archive,(digest(archive)+'  '+BUNDLE.name+'\n').encode(),len(files)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    manifest,archive,archive_hash,count=expected()
    if args.check:
        for path,data in [(MANIFEST,manifest),(BUNDLE,archive),(ARCHIVE_HASH,archive_hash)]:
            assert path.read_bytes()==data, f'Archive/manifest is stale: {path}'
        with zipfile.ZipFile(BUNDLE) as z:
            assert z.testzip() is None
        print(f'PASS: {count} source files match the manifest and deterministic archive.')
    else:
        OUT.mkdir(exist_ok=True)
        MANIFEST.write_bytes(manifest);BUNDLE.write_bytes(archive);ARCHIVE_HASH.write_bytes(archive_hash)
        print(f'Built {BUNDLE.name}: {len(archive)} bytes, {count} source files plus manifest.')

if __name__=='__main__':
    main()
