#!/usr/bin/env python3
"""Create/check the portable submission archive without build caches or TeX logs."""
import argparse
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / 'submission.zip'
EXCLUDED_SUFFIXES = {'.aux', '.log', '.out', '.toc', '.fls', '.fdb_latexmk', '.pyc'}


def payload():
    return {
        f'{ROOT.name}/{path.relative_to(ROOT).as_posix()}': path.read_bytes()
        for path in sorted(ROOT.rglob('*'))
        if path.is_file() and path != ARCHIVE
        and not any(part in {'__pycache__', '.lake', 'tmp'} for part in path.relative_to(ROOT).parts)
        and path.suffix not in EXCLUDED_SUFFIXES
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    files = payload()
    if not args.check:
        with ZipFile(ARCHIVE, 'w', compression=ZIP_DEFLATED) as archive:
            for name, data in files.items():
                entry = ZipInfo(name, (2026, 11, 29, 0, 0, 0))
                entry.compress_type = ZIP_DEFLATED
                entry.external_attr = 0o644 << 16
                archive.writestr(entry, data)
    with ZipFile(ARCHIVE) as archive:
        assert archive.testzip() is None
        assert set(archive.namelist()) == set(files)
        for name, data in files.items():
            assert archive.read(name) == data, name
    print(f'Archive agrees byte-for-byte with all {len(files)} deliverable files.')


if __name__ == '__main__':
    main()
