#!/usr/bin/env python3
"""Reproducibly package paper, sources and the independent Palomar project."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_STORED

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'submission'
SKIP_PARTS={'submission','__pycache__','.lake'}
SKIP_SUFFIXES={'.pyc','.aux','.log','.out','.toc','.fdb_latexmk','.fls'}

def payload():
    return [(p.relative_to(ROOT).as_posix(),p.read_bytes())
            for p in sorted(ROOT.rglob('*')) if p.is_file()
            and not (set(p.relative_to(ROOT).parts)&SKIP_PARTS)
            and p.suffix not in SKIP_SUFFIXES]

def main():
    OUT.mkdir(exist_ok=True)
    files=payload()
    manifest=''.join(f'{sha256(data).hexdigest()}  {name}\n' for name,data in files)
    (OUT/'source-manifest.sha256').write_text(manifest)
    archive=OUT/'weighted-small-palomar.zip'
    with ZipFile(archive,'w',compression=ZIP_STORED) as z:
        for name,data in files+[('SOURCE-MANIFEST.sha256',manifest.encode())]:
            info=ZipInfo(ROOT.name+'/'+name,date_time=(2026,11,29,0,0,0))
            info.compress_type=ZIP_STORED
            info.external_attr=0o100644<<16
            z.writestr(info,data)
    with ZipFile(archive) as z:
        assert z.testzip() is None
        for name,data in files:
            assert z.read(ROOT.name+'/'+name)==data
    digest=sha256(archive.read_bytes()).hexdigest()
    (OUT/'SHA256SUMS').write_text(f'{digest}  {archive.name}\n')
    print(f'{len(files)} payload files; archive hashes and contents verified')
    print(f'{digest}  {archive.name}')

if __name__=='__main__':main()
