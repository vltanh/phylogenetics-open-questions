#!/usr/bin/env python3
"""Build or replay a deterministic complete submission archive."""
from pathlib import Path
import argparse,hashlib,io,json,zipfile
ROOT=Path(__file__).resolve().parents[1]
EXCLUDE={'submission.zip','MANIFEST.json','ARCHIVE_SHA256.txt'}
SUFFIX={'.aux','.log','.out','.pyc'}
def source_files():
    return sorted(p for p in ROOT.rglob('*') if p.is_file() and p.name not in EXCLUDE
                  and p.suffix not in SUFFIX and '__pycache__' not in p.parts and '.lake' not in p.parts)
def digest(data):return hashlib.sha256(data).hexdigest()
def make():
    files=source_files()
    manifest=(json.dumps({'format':'sha256','files':{p.relative_to(ROOT).as_posix():digest(p.read_bytes()) for p in files}},indent=2)+'\n').encode()
    result=io.BytesIO()
    with zipfile.ZipFile(result,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for path,data in [(p.relative_to(ROOT).as_posix(),p.read_bytes()) for p in files]+[('MANIFEST.json',manifest)]:
            item=zipfile.ZipInfo(ROOT.name+'/'+path,(2026,11,29,0,0,0))
            item.compress_type=zipfile.ZIP_DEFLATED
            item.external_attr=0o100644<<16
            z.writestr(item,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    return manifest,result.getvalue()
parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
manifest,archive=make();sha=digest(archive)
checksum=(sha+'  submission.zip\n').encode()
if args.check:
    assert (ROOT/'MANIFEST.json').read_bytes()==manifest
    assert (ROOT/'submission.zip').read_bytes()==archive
    assert (ROOT/'ARCHIVE_SHA256.txt').read_bytes()==checksum
    with zipfile.ZipFile(io.BytesIO(archive)) as z:assert z.testzip() is None
    print('Archive, source hashes and deterministic reproduction verified:',sha)
else:
    (ROOT/'MANIFEST.json').write_bytes(manifest)
    (ROOT/'submission.zip').write_bytes(archive)
    (ROOT/'ARCHIVE_SHA256.txt').write_bytes(checksum)
    print('Packaged',len(json.loads(manifest)['files']),'files; SHA-256',sha)
