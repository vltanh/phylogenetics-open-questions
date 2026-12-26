#!/usr/bin/env python3
"""Build a reproducible source archive; this never runs Lean or Palomar."""
from pathlib import Path
import hashlib
import io
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {'submission.zip', 'submission.sha256', 'checks/artifact_manifest.json'}
IGNORED_PARTS = {'.git', '.lake', '__pycache__'}
IGNORED_SUFFIXES = {'.aux', '.log', '.out', '.toc', '.fls', '.fdb_latexmk', '.pyc'}
FIXED_TIME = (2026, 11, 30, 0, 0, 0)


def source_payloads():
    payloads = {}
    for path in sorted(ROOT.rglob('*')):
        rel = path.relative_to(ROOT)
        if any(part in IGNORED_PARTS for part in rel.parts):
            continue
        if rel.as_posix() in EXCLUDED or path.suffix in IGNORED_SUFFIXES:
            continue
        if path.is_symlink():
            raise ValueError(f'Unexpected symlink: {rel}')
        if path.is_file():
            payloads[rel.as_posix()] = path.read_bytes()
    return payloads


def manifest_bytes(payloads):
    record = {
        'format_version': 1,
        'question': 'roch2021.2',
        'archive_root': ROOT.name,
        'archive_timestamp_utc': '2026-11-30T00:00:00Z',
        'verification_status': 'mathematically-and-source-reviewed-uncompiled',
        'files': {
            name: {'sha256': hashlib.sha256(body).hexdigest(), 'bytes': len(body)}
            for name, body in sorted(payloads.items())
        },
    }
    return (json.dumps(record, indent=2, ensure_ascii=False) + '\n').encode()


def archive_bytes(payloads, manifest):
    all_files = dict(payloads)
    all_files['checks/artifact_manifest.json'] = manifest
    output = io.BytesIO()
    with zipfile.ZipFile(output, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, body in sorted(all_files.items()):
            entry = zipfile.ZipInfo(ROOT.name + '/' + name, date_time=FIXED_TIME)
            entry.create_system = 3
            entry.external_attr = (0o100644 << 16)
            entry.compress_type = zipfile.ZIP_DEFLATED
            archive.writestr(entry, body, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    return output.getvalue()


def main():
    payloads = source_payloads()
    manifest = manifest_bytes(payloads)
    archive = archive_bytes(payloads, manifest)
    (ROOT/'checks/artifact_manifest.json').write_bytes(manifest)
    (ROOT/'submission.zip').write_bytes(archive)
    digest = hashlib.sha256(archive).hexdigest()
    (ROOT/'submission.sha256').write_text(digest + '  submission.zip\n')
    print(f'Built deterministic submission.zip: {len(payloads)} source files plus manifest, {len(archive)} bytes.')
    print(f'SHA-256 {digest}')


if __name__ == '__main__':
    main()
