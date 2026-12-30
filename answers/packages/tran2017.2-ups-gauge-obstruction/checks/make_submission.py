#!/usr/bin/env python3
"""Deterministic source archive, checksum manifest, and byte-for-byte readback."""
from pathlib import Path
import argparse
import hashlib
import io
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED_NAMES = {'submission.zip', 'submission.zip.sha256', 'MANIFEST.sha256'}
EXCLUDED_PARTS = {'__pycache__', '.lake', '.git'}
EXCLUDED_SUFFIXES = {'.pyc', '.aux', '.log', '.out', '.toc', '.olean', '.ilean'}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def source_files():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and p.name not in EXCLUDED_NAMES
                  and not set(p.relative_to(ROOT).parts) & EXCLUDED_PARTS
                  and p.suffix not in EXCLUDED_SUFFIXES)

def archive_bytes(payload):
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in sorted(payload.items()):
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            z.writestr(info, data, compresslevel=9)
    return buffer.getvalue()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    check = parser.parse_args().check

    def artifact(name, data):
        path = ROOT / name
        if check:
            if path.read_bytes() != data:
                raise SystemExit("Stale artifact " + name)
        else:
            path.write_bytes(data)

    payload = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in source_files()}
    manifest = ''.join(f'{digest(data)}  {name}\n' for name, data in sorted(payload.items())).encode()
    artifact('MANIFEST.sha256', manifest)
    payload['MANIFEST.sha256'] = manifest
    archive = archive_bytes(payload)
    assert archive == archive_bytes(payload), 'Archive serialization is not deterministic'
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        assert z.testzip() is None
        assert z.namelist() == sorted(payload)
        for name, data in payload.items():
            assert z.read(name) == data
    artifact('submission.zip', archive)
    archive_hash = digest(archive)
    artifact('submission.zip.sha256', f'{archive_hash}  submission.zip\n'.encode())
    print(json.dumps({'archive': 'submission.zip', 'entries': len(payload),
                      'bytes': len(archive), 'sha256': archive_hash,
                      'determinism': 'passed', 'readback': 'all bytes matched'}, indent=2))

if __name__ == '__main__':
    main()
