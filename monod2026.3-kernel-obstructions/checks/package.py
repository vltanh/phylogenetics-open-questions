#!/usr/bin/env python3
"""Build or verify a deterministic self-contained Palomar source archive."""
import hashlib
import io
import sys
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ARCHIVE = 'palomar-submission.zip'
MANIFEST = 'ARTIFACTS.sha256'
OUTER = 'SHA256SUMS'
EXCLUDED = {ARCHIVE, MANIFEST, OUTER}


def files():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
        and p.name not in EXCLUDED and not any(x in {'.lake', '__pycache__'} for x in p.parts)
        and p.suffix not in {'.pyc', '.aux', '.log', '.out', '.toc'})


def sha(data):
    return hashlib.sha256(data).hexdigest()


def build():
    paths = files()
    manifest = ''.join(f'{sha(p.read_bytes())}  {p.relative_to(ROOT).as_posix()}\n' for p in paths).encode()
    entries = [(p.relative_to(ROOT).as_posix(), p.read_bytes()) for p in paths]
    entries.append((MANIFEST, manifest))
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, content in sorted(entries):
            info = zipfile.ZipInfo(name, (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            info.create_system = 3
            z.writestr(info, content, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    archive = stream.getvalue()
    outer = manifest + f'{sha(manifest)}  {MANIFEST}\n{sha(archive)}  {ARCHIVE}\n'.encode()
    return {MANIFEST: manifest, ARCHIVE: archive, OUTER: outer}, len(entries)


if __name__ == '__main__':
    assert all(a == '--check' for a in sys.argv[1:]), 'Usage: package.py [--check]'
    generated, count = build()
    for name, content in generated.items():
        if '--check' in sys.argv:
            assert (ROOT/name).read_bytes() == content, f'{name} is out of date'
        else:
            (ROOT/name).write_bytes(content)
    print(f'{count} archive members; SHA256 {sha(generated[ARCHIVE])}; ' +
          ('verified' if '--check' in sys.argv else 'written'))
