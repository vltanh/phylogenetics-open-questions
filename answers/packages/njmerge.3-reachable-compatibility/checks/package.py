#!/usr/bin/env python3
"""Deterministic, byte-verified source/PDF Palomar preparation archive."""
from pathlib import Path
import argparse
import hashlib
import io
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT/'palomar-submission.zip'
ARCHIVE_ROOT = 'njmerge.3-reachable-compatibility'
MANIFEST = ROOT/'MANIFEST.sha256'
SIDECAR = ROOT/'palomar-submission.zip.sha256'
TEMP_SUFFIXES = {'.aux', '.log', '.out', '.toc', '.fls', '.fdb_latexmk', '.pyc'}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def sources():
    out = {}
    for path in sorted(ROOT.rglob('*')):
        if not path.is_file() or path in (ARCHIVE, MANIFEST, SIDECAR):
            continue
        rel = path.relative_to(ROOT)
        if any(p in {'.lake', '__pycache__', '.git'} for p in rel.parts):
            continue
        if path.suffix in TEMP_SUFFIXES:
            continue
        out[rel.as_posix()] = path.read_bytes()
    return out


def expected():
    content = sources()
    manifest = ''.join(f'{sha(data)}  {name}\n' for name, data in content.items()).encode()
    content['MANIFEST.sha256'] = manifest
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name in sorted(content):
            item = zipfile.ZipInfo(ARCHIVE_ROOT+'/'+name, (2026, 11, 29, 0, 0, 0))
            item.compress_type = zipfile.ZIP_DEFLATED
            item.external_attr = 0o100644 << 16
            z.writestr(item, content[name])
    data = stream.getvalue()
    return content, manifest, data


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    content, manifest, data = expected()
    sidecar = f'{sha(data)}  {ARCHIVE.name}\n'.encode()
    if args.check:
        assert MANIFEST.read_bytes() == manifest
        assert ARCHIVE.read_bytes() == data
        assert SIDECAR.read_bytes() == sidecar
    else:
        MANIFEST.write_bytes(manifest); ARCHIVE.write_bytes(data); SIDECAR.write_bytes(sidecar)
    with zipfile.ZipFile(ARCHIVE) as z:
        assert z.testzip() is None
        assert set(z.namelist()) == {ARCHIVE_ROOT+'/'+n for n in content}
        for name, value in content.items():
            assert z.read(ARCHIVE_ROOT+'/'+name) == value
    print(f'PASS: {len(content)} archive members, exact bytes/CRC/manifest; sha256 {sha(data)}')


if __name__ == '__main__':
    main()
