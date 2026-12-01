#!/usr/bin/env python3
"""Build or verify a deterministic, source-hashed, uncompiled Palomar handoff."""
from pathlib import Path
import argparse
import hashlib
import io
import json
import re
import subprocess
import sys
import zipfile

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
GENERATED = {'MANIFEST.json', 'submission.zip', 'submission.sha256'}
IGNORED_PARTS = {'.lake', '__pycache__'}
IGNORED_SUFFIXES = {'.pyc', '.aux', '.log', '.out', '.fls', '.fdb_latexmk'}
STAMP = (2026, 11, 29, 0, 0, 0)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def payload():
    files = {}
    for path in sorted(ROOT.rglob('*')):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT)
        if (rel.as_posix() in GENERATED or set(rel.parts) & IGNORED_PARTS
                or path.suffix in IGNORED_SUFFIXES or path.name.startswith('texput.')):
            continue
        if path.is_symlink():
            raise ValueError(f'Symlink is not an independent payload: {rel}')
        files[rel.as_posix()] = path.read_bytes()
    return files


def validate_sources(files):
    subprocess.run([sys.executable, str(ROOT / 'lean/scripts/sync_palomar.py'), '--check'],
                   check=True, cwd=ROOT, stdout=subprocess.DEVNULL)
    meta_path = 'lean/palomar/IndelProfile/formalization.yaml'
    assert files['formalization.yaml'] == files[meta_path], 'Metadata copies differ'
    meta = yaml.safe_load(files['formalization.yaml'])
    schema = json.loads(files['checks/v0.4.schema.json'])
    jsonschema.Draft7Validator.check_schema(schema)
    jsonschema.Draft7Validator(schema).validate(meta)
    comp = json.loads(files['lean/palomar/IndelProfile/comparator.json'])
    targets = comp['theorem_names']
    assert len(targets) == 21 and len(set(targets)) == 21
    assert targets == [row['lean'] for row in meta['alignment']['statements']]
    assert all(row['status'] == 'proof-written-uncompiled'
               for row in meta['alignment']['statements'])
    challenge = files['lean/palomar/IndelProfile/Challenge.lean'].decode()
    assert len(re.findall(r'^  sorry$', challenge, re.M)) == len(targets)
    lock = json.loads(files['lean/lake-manifest.json'])
    assert len(lock['packages']) == 9
    assert all(re.fullmatch('[0-9a-f]{40}', pkg['rev']) for pkg in lock['packages'])
    mathlib = next(pkg for pkg in lock['packages'] if pkg['name'] == 'mathlib')
    assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert files['lean/lean-toolchain'].decode().strip() == 'leanprover/lean4:v4.37.0-rc1'
    assert files['docs/paper.pdf'].startswith(b'%PDF-')
    return {'schema': 'official v0.4', 'targets': len(targets),
            'pinned_dependencies': len(lock['packages']), 'lean_compiled': False}


def serialized_manifest(files):
    obj = {'format': 'sha256-source-manifest-v1', 'question_id': 'thorne1992.2',
           'status': 'Partial', 'lean_compiled': False,
           'note': 'Hashes payload files; excludes this manifest and archive/checksum.',
           'files': {name: {'sha256': digest(data), 'bytes': len(data)}
                     for name, data in sorted(files.items())}}
    return (json.dumps(obj, indent=2, ensure_ascii=False) + '\n').encode()


def archive_bytes(files):
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, 'w', compression=zipfile.ZIP_DEFLATED,
                         compresslevel=9, strict_timestamps=True) as archive:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(name, STAMP)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    return buf.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='Verify without writing')
    args = parser.parse_args()
    files = payload()
    report = validate_sources(files)
    manifest = serialized_manifest(files)
    bundle = dict(files)
    bundle['MANIFEST.json'] = manifest
    archive = archive_bytes(bundle)
    checksum = (digest(archive) + '  submission.zip\n').encode()
    expected = {'MANIFEST.json': manifest, 'submission.zip': archive,
                'submission.sha256': checksum}
    if args.check:
        for name, data in expected.items():
            assert (ROOT / name).read_bytes() == data, f'Stale or damaged artifact: {name}'
        with zipfile.ZipFile(io.BytesIO(archive)) as packed:
            assert set(packed.namelist()) == set(bundle)
            assert packed.testzip() is None
            for name, data in bundle.items():
                assert packed.read(name) == data, name
    else:
        for name, data in expected.items():
            (ROOT / name).write_bytes(data)
    report.update({'payload_files': len(files), 'archive_files': len(bundle),
                   'archive_sha256': digest(archive), 'bytes': len(archive),
                   'deterministic_archive': True, 'check_only': args.check})
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
