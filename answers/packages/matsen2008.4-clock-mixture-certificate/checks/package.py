#!/usr/bin/env python3
"""Build/check a deterministic submission archive; does not execute Lean."""
from pathlib import Path
import argparse, hashlib, io, zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = 'palomar-submission.zip'
EXCLUDE = {ARCHIVE, ARCHIVE + '.sha256', 'SHA256SUMS'}

def payload():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and p.name not in EXCLUDE
                  and not any(x in p.parts for x in ('.lake', '__pycache__', '.git'))
                  and p.suffix not in ('.aux', '.log', '.out', '.fls', '.fdb_latexmk', '.pyc'))

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    items = [(str(p.relative_to(ROOT)), p.read_bytes()) for p in payload()]
    manifest = ''.join(f'{digest(data)}  {name}\n' for name, data in items).encode()
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in items + [('SHA256SUMS', manifest)]:
            info = zipfile.ZipInfo(f'{ROOT.name}/{name}', date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compresslevel=9)
    archive = buf.getvalue()
    checksum = f'{digest(archive)}  {ARCHIVE}\n'.encode()
    outputs = {'SHA256SUMS': manifest, ARCHIVE: archive, ARCHIVE + '.sha256': checksum}
    if args.check:
        for name, data in outputs.items():
            assert (ROOT / name).read_bytes() == data, f'Stale or inconsistent: {name}'
        with zipfile.ZipFile(io.BytesIO(archive)) as z:
            assert z.testzip() is None
    else:
        for name, data in outputs.items():
            (ROOT / name).write_bytes(data)
    print(f'PASS: {len(items)} payload files, {len(archive)} archive bytes; deterministic checksums match.')
    print('This archive check does not compile, elaborate, or kernel-verify the Lean draft.')

if __name__ == '__main__':
    main()
