#!/usr/bin/env python3
"""Build or verify the deterministic, self-contained submission payload.

Run from any directory. This does not compile Lean or submit anything.
"""
from pathlib import Path
import argparse
import hashlib
import io
import zipfile

ROOT = Path(__file__).resolve().parents[1]
GENERATED = {'submission.zip', 'submission.zip.sha256', 'SUBMISSION_FILES.sha256'}
SKIP_PARTS = {'.lake', '__pycache__', '.git'}
SKIP_SUFFIXES = {'.pyc', '.aux', '.log', '.out', '.toc', '.fls', '.fdb_latexmk', '.synctex.gz'}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def expected():
    files = {}
    for path in sorted(ROOT.rglob('*')):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT)
        if any(p in SKIP_PARTS for p in rel.parts):
            continue
        if rel.as_posix() in GENERATED or any(path.name.endswith(s) for s in SKIP_SUFFIXES):
            continue
        files[rel.as_posix()] = path.read_bytes()
    manifest = ''.join(f'{digest(data)}  {name}\n' for name, data in files.items()).encode()
    files['SUBMISSION_FILES.sha256'] = manifest
    output = io.BytesIO()
    with zipfile.ZipFile(output, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name in sorted(files):
            info = zipfile.ZipInfo(f'{ROOT.name}/{name}', date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, files[name], compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    payload = output.getvalue()
    checksum = f'{digest(payload)}  submission.zip\n'.encode()
    return manifest, payload, checksum, len(files)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    manifest, payload, checksum, count = expected()
    products = {'SUBMISSION_FILES.sha256': manifest, 'submission.zip': payload,
                'submission.zip.sha256': checksum}
    for name, data in products.items():
        path = ROOT / name
        if args.check:
            assert path.read_bytes() == data, f'Out of date: {path}; rebuild this package'
        else:
            path.write_bytes(data)
    with zipfile.ZipFile(io.BytesIO(payload)) as archive:
        assert archive.testzip() is None
        assert len(archive.namelist()) == count
    print(f'PASS: {ROOT.name}; {count} archived files; sha256={digest(payload)}')


if __name__ == '__main__':
    main()
