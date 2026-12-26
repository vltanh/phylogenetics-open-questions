#!/usr/bin/env python3
"""Build or verify a byte-reproducible source/PDF submission archive."""
from pathlib import Path
from io import BytesIO
import argparse, hashlib, json, zipfile
ROOT=Path(__file__).resolve().parents[1]
ARCHIVE=ROOT/'submission.zip'
MANIFEST=ROOT/'MANIFEST.sha256'
EXCLUDE_SUFFIX={'.aux','.log','.out','.toc','.pyc','.olean','.ilean'}
EXCLUDE_PARTS={'.git','.lake','__pycache__'}

def paths():
    return sorted(p for p in ROOT.rglob('*') if p.is_file() and p not in (ARCHIVE,MANIFEST)
        and not EXCLUDE_PARTS.intersection(p.relative_to(ROOT).parts) and p.suffix not in EXCLUDE_SUFFIX)

def manifest_bytes(files):
    return ''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n' for p in files).encode()

def archive_bytes(files,manifest):
    buffer=BytesIO()
    entries={p.relative_to(ROOT).as_posix():p.read_bytes() for p in files};entries['MANIFEST.sha256']=manifest
    with zipfile.ZipFile(buffer,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for name,data in sorted(entries.items()):
            info=zipfile.ZipInfo(ROOT.name+'/'+name,date_time=(2026,11,29,0,0,0))
            info.create_system=3;info.external_attr=0o100644<<16;info.compress_type=zipfile.ZIP_DEFLATED
            z.writestr(info,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    return buffer.getvalue()

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
    files=paths();manifest=manifest_bytes(files);archive=archive_bytes(files,manifest)
    if args.check:
        assert MANIFEST.read_bytes()==manifest, 'Manifest does not match sources'
        assert ARCHIVE.read_bytes()==archive, 'Archive is not the deterministic package of current sources'
        with zipfile.ZipFile(ARCHIVE) as z:assert z.testzip() is None
    else:
        MANIFEST.write_bytes(manifest);ARCHIVE.write_bytes(archive)
    print(json.dumps({'files':len(files)+1,'archive_bytes':len(archive),'archive_sha256':hashlib.sha256(archive).hexdigest(),
        'status':'verified' if args.check else 'packaged'}))
if __name__=='__main__':main()
