#!/usr/bin/env python3
"""Build a deterministic archive of the current package (including the existing PDF).

Reproducibility is byte-for-byte for unchanged input files. No files outside this
question directory are read or included. No external submission is performed.
"""
import hashlib
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parent.parent
EXCLUDE_NAMES = {'submission.zip', 'submission.sha256', 'MANIFEST.sha256'}
EXCLUDE_PARTS = {'__pycache__', '.lake', 'rendered', '.git'}
EXCLUDE_SUFFIXES = {'.aux', '.log', '.out', '.toc', '.synctex.gz', '.pyc'}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    files = []
    for path in sorted(ROOT.rglob('*')):
        if not path.is_file() or path.name in EXCLUDE_NAMES:
            continue
        relative = path.relative_to(ROOT)
        if any(p in EXCLUDE_PARTS for p in relative.parts) or path.suffix in EXCLUDE_SUFFIXES:
            continue
        files.append((relative.as_posix(), path.read_bytes()))
    manifest = ''.join(f'{digest(data)}  {name}\n' for name, data in files).encode()
    (ROOT / 'MANIFEST.sha256').write_bytes(manifest)
    files.append(('MANIFEST.sha256', manifest))
    archive = ROOT / 'submission.zip'
    with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in files:
            info = zipfile.ZipInfo(ROOT.name + '/' + name, (2026, 11, 29, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            z.writestr(info, data, compresslevel=9)
    checksum = digest(archive.read_bytes())
    (ROOT / 'submission.sha256').write_text(f'{checksum}  submission.zip\n')
    print(f'Created submission.zip with {len(files)} files; SHA-256 {checksum}')


if __name__ == '__main__':
    main()
