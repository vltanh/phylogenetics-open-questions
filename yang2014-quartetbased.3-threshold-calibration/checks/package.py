#!/usr/bin/env python3
"""Build a reproducible source archive and verify its file hashes."""
from pathlib import Path
from hashlib import sha256
import zipfile

ROOT=Path(__file__).resolve().parents[1]
SKIP={'submission.zip','SHA256SUMS'}
SUFFIX_SKIP={'.aux','.log','.out','.toc','.fls','.fdb_latexmk','.pyc'}


def sources():
    return sorted(p for p in ROOT.rglob('*') if p.is_file() and p.name not in SKIP
                  and p.suffix not in SUFFIX_SKIP and '__pycache__' not in p.parts
                  and '.lake' not in p.parts)


def main():
    files=sources()
    manifest=''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n'
                     for p in files)
    (ROOT/'SHA256SUMS').write_text(manifest)
    with zipfile.ZipFile(ROOT/'submission.zip','w',zipfile.ZIP_DEFLATED) as archive:
        for p in files+[ROOT/'SHA256SUMS']:
            name=ROOT.name+'/'+p.relative_to(ROOT).as_posix()
            info=zipfile.ZipInfo(name,(2026,11,29,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o100644<<16
            archive.writestr(info,p.read_bytes())
    with zipfile.ZipFile(ROOT/'submission.zip') as archive:
        for p in files+[ROOT/'SHA256SUMS']:
            assert archive.read(ROOT.name+'/'+p.relative_to(ROOT).as_posix())==p.read_bytes()
        assert len(archive.namelist())==len(files)+1
    print(f'{len(files)} source files hashed; archive verified byte-for-byte.')


if __name__=='__main__':main()
