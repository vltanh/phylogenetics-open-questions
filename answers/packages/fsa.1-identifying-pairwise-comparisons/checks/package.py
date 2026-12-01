#!/usr/bin/env python3
"""Create/check a deterministic complete submission ZIP and SHA-256 manifests."""
from pathlib import Path
import argparse
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / 'palomar-submission.zip'
MANIFEST = ROOT / 'SHA256SUMS'
ARCHIVE_HASH = ROOT / 'palomar-submission.zip.sha256'
EXCLUDED = {ARCHIVE.name, MANIFEST.name, ARCHIVE_HASH.name}
SKIP_DIRS = {'__pycache__', '.lake', 'rendered'}
SKIP_SUFFIXES = {'.pyc', '.aux', '.log', '.out', '.toc'}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def payload():
    return {p.relative_to(ROOT).as_posix(): p.read_bytes()
            for p in sorted(ROOT.rglob('*'))
            if p.is_file() and p.name not in EXCLUDED
            and not (set(p.relative_to(ROOT).parts) & SKIP_DIRS)
            and p.suffix not in SKIP_SUFFIXES}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check', action='store_true')
    args = ap.parse_args()
    files = payload()
    manifest = ''.join(f'{digest(data)}  {name}\n' for name, data in sorted(files.items())).encode()
    if args.check:
        assert MANIFEST.read_bytes() == manifest, 'Source manifest is stale'
    else:
        MANIFEST.write_bytes(manifest)
    files[MANIFEST.name] = manifest
    if not args.check:
        with zipfile.ZipFile(ARCHIVE, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
            for name, data in sorted(files.items()):
                info = zipfile.ZipInfo(ROOT.name + '/' + name, (2026, 11, 29, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o100644 << 16
                z.writestr(info, data)
        ARCHIVE_HASH.write_text(digest(ARCHIVE.read_bytes()) + '  ' + ARCHIVE.name + '\n')
    assert ARCHIVE_HASH.read_text() == digest(ARCHIVE.read_bytes()) + '  ' + ARCHIVE.name + '\n'
    with zipfile.ZipFile(ARCHIVE) as z:
        expected = {ROOT.name + '/' + name: data for name, data in files.items()}
        assert set(z.namelist()) == set(expected), 'Unexpected archive members'
        assert z.testzip() is None, 'Corrupt ZIP member'
        for name, data in expected.items():
            assert z.read(name) == data, 'Archive/source mismatch: ' + name
    print(f'PASS archive integrity: {len(files)} entries; '
          f'{len(files) - 1} SHA-256 source digests; {ARCHIVE.stat().st_size} bytes.')


if __name__ == '__main__':
    main()
