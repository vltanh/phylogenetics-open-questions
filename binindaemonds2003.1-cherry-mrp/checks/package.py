#!/usr/bin/env python3
"""Build or verify a deterministic review bundle; does not execute Lean."""
from pathlib import Path
import argparse
import hashlib
import io
import json
import subprocess
import sys
import tomllib
import zipfile

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
FIXED_TIME = (2026, 11, 30, 0, 0, 0)
EXTENSIONS = {'.md', '.tex', '.pdf', '.lean', '.toml', '.json', '.yaml', '.py', '.txt'}


def source_files():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and not any(x in {'submission', '.lake', '__pycache__'}
                              for x in p.relative_to(ROOT).parts)
                  and (p.suffix in EXTENSIONS or p.name in {'LICENSE', 'lean-toolchain', '.gitignore'}))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def expected_outputs():
    lake = tomllib.loads((ROOT / 'lean/lakefile.toml').read_text())
    manifest = json.loads((ROOT / 'lean/lake-manifest.json').read_text())
    assert lake['name'] == manifest['name'] == 'CherryMRP'
    mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
    assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    meta_path = ROOT / 'lean/palomar/CherryMRP/formalization.yaml'
    schema = json.loads((ROOT / 'checks/v0.4.schema.json').read_text())
    jsonschema.Draft7Validator(schema).validate(yaml.safe_load(meta_path.read_text()))
    subprocess.run([sys.executable, str(ROOT / 'lean/scripts/sync_targets.py'), '--check'], check=True)
    contents = {str(p.relative_to(ROOT)): p.read_bytes() for p in source_files()}
    sums = ''.join(f'{digest(data)}  {name}\n' for name, data in contents.items())
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, data in {**contents, 'submission/SHA256SUMS': sums.encode()}.items():
            entry = zipfile.ZipInfo(ROOT.name + '/' + name, FIXED_TIME)
            entry.compress_type = zipfile.ZIP_DEFLATED
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data)
    bundle = buffer.getvalue()
    return {
        ROOT / 'submission/SHA256SUMS': sums.encode(),
        ROOT / 'submission/palomar-submission.zip': bundle,
        ROOT / 'submission/archive.sha256': (digest(bundle) + '  palomar-submission.zip\n').encode(),
    }, len(contents)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    outputs, count = expected_outputs()
    for path, expected in outputs.items():
        if args.check:
            assert path.read_bytes() == expected, 'bundle/source drift: ' + str(path)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(expected)
    print(f'Official v0.4 schema valid; deterministic bundle matches {count} source files; Lean not compiled')
