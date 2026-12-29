#!/usr/bin/env python3
"""Deterministic submission archive and full manifest; no compilation."""
from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import argparse
import hashlib
import io

ROOT=Path(__file__).resolve().parents[1]
EXCLUDED={'.aux','.log','.out','.toc','.pyc'}


def make():
    files={}
    for p in sorted(ROOT.rglob('*')):
        if not p.is_file():continue
        rel=p.relative_to(ROOT)
        if any(part in {'submission','__pycache__','.lake'} for part in rel.parts):continue
        if p.suffix in EXCLUDED:continue
        files[str(rel)]=p.read_bytes()
    manifest=''.join(f'{hashlib.sha256(b).hexdigest()}  {name}\n' for name,b in files.items())
    files['MANIFEST.sha256']=manifest.encode()
    buf=io.BytesIO()
    with ZipFile(buf,'w',compression=ZIP_DEFLATED,compresslevel=9) as z:
        for name,b in sorted(files.items()):
            info=ZipInfo(name,date_time=(1980,1,1,0,0,0))
            info.compress_type=ZIP_DEFLATED
            info.external_attr=0o100644<<16
            z.writestr(info,b,compress_type=ZIP_DEFLATED,compresslevel=9)
    return buf.getvalue(),manifest,len(files)


def run(check=False):
    data,manifest,n=make()
    target=ROOT/'submission/book-median-palomar.zip'
    sums=f'{hashlib.sha256(data).hexdigest()}  book-median-palomar.zip\n'
    if check:
        assert target.read_bytes()==data,'archive differs from deterministic source package'
        assert (target.parent/'SHA256SUMS').read_text()==sums
        assert (target.parent/'MANIFEST.sha256').read_text()==manifest
    else:
        target.parent.mkdir(exist_ok=True)
        target.write_bytes(data)
        (target.parent/'SHA256SUMS').write_text(sums)
        (target.parent/'MANIFEST.sha256').write_text(manifest)
    print(f'{"Checked" if check else "Created"} {target.name}: {n} entries, {len(data)} bytes')
    print(sums.strip())

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true')
    run(parser.parse_args().check)
