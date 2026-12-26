#!/usr/bin/env python3
"""Build a deterministic source submission archive and SHA-256 payload manifest."""
from hashlib import sha256
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / 'palomar-submission.zip'
MANIFEST = ROOT / 'SHA256SUMS.txt'
OMIT_SUFFIXES = {'.aux', '.log', '.out', '.toc', '.pyc', '.synctex.gz'}
OMIT_PARTS = {'__pycache__', '.lake', 'rendered', '.git'}


def main():
    files = sorted(p for p in ROOT.rglob('*')
                   if p.is_file() and p not in {ARCHIVE, MANIFEST}
                   and not any(s in OMIT_PARTS for s in p.relative_to(ROOT).parts)
                   and p.suffix not in OMIT_SUFFIXES)
    manifest = ''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n'
                       for p in files)
    MANIFEST.write_text(manifest)
    with zipfile.ZipFile(ARCHIVE, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted([*files, MANIFEST]):
            info = zipfile.ZipInfo(ROOT.name + '/' + p.relative_to(ROOT).as_posix(),
                                   date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    print(f'{len(files)} payload files; archive {ARCHIVE.name}; sha256 {sha256(ARCHIVE.read_bytes()).hexdigest()}')


if __name__ == '__main__':
    main()
