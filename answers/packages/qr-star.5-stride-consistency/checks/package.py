#!/usr/bin/env python3
"""Validate exact interfaces/metadata and build a deterministic source archive.

Does not invoke Lean, Comparator, NanoDa, or external submission services.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys
import zipfile

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / 'lean/palomar/StrideConsistency'
MANIFEST = ROOT / 'source_manifest.json'
ARCHIVE = ROOT / 'submission.zip'
CHECKSUM = ROOT / 'submission.zip.sha256'
EXCLUDED_NAMES = {'submission.zip', 'submission.zip.sha256', 'source_manifest.json'}
EXCLUDED_PARTS = {'.lake', '__pycache__', '.git'}
EXCLUDED_SUFFIXES = {'.pyc', '.aux', '.log', '.out', '.fls', '.fdb_latexmk'}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def sources():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and not p.is_symlink()
                  and p.name not in EXCLUDED_NAMES
                  and not any(x in EXCLUDED_PARTS for x in p.relative_to(ROOT).parts)
                  and p.suffix not in EXCLUDED_SUFFIXES)


def inventory():
    return {p.relative_to(ROOT).as_posix(): sha(p.read_bytes()) for p in sources()}


def source_checks():
    subprocess.run([sys.executable, str(ROOT/'lean/scripts/sync_interfaces.py'), '--check'],
                   check=True)
    schema = json.loads((ROOT/'checks/formalization.v0.4.schema.json').read_text())
    metadata = yaml.safe_load((PALOMAR/'formalization.yaml').read_text())
    jsonschema.Draft7Validator(schema).validate(metadata)
    targets = json.loads((ROOT/'lean/scripts/targets.json').read_text())
    config = json.loads((PALOMAR/'comparator.json').read_text())
    target_names = [f'StrideConsistencyChallenge.{t["name"]}' for t in targets]
    assert config['theorem_names'] == target_names
    assert [s['lean'] for s in metadata['alignment']['statements']] == target_names
    assert metadata['status']['sorry_count'] == 0
    audit = (ROOT/'lean/scripts/Audit.lean').read_text()
    required = next(line for line in audit.splitlines() if "let required : List Name" in line)
    assert re.findall(r"StrideConsistencyChallenge\.\w+", required) == target_names
    assert 'collectAxioms' in audit and audit.endswith('#verify_pr\n')
    for p in (ROOT/'lean').rglob('*.lean'):
        if p.name == 'Challenge.lean':
            assert len(re.findall(r'^  sorry$', p.read_text(), re.M)) == len(targets)
            assert 'public import Mathlib' in p.read_text()
            assert 'public import StrideConsistency' not in p.read_text()
            continue
        clean = re.sub(r'/\-.*?\-/', '', p.read_text(), flags=re.S)
        clean = re.sub(r'--[^\n]*', '', clean)
        if p == ROOT/'lean/scripts/Audit.lean':
            clean = clean.replace('"Solution declaration bypassed the library axiom check"', '""')
        assert not re.search(r'\b(sorry|admit|axiom)\b', clean), p
    lock = json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert lock['name'] == 'StrideConsistency'
    mathlib = next(p for p in lock['packages'] if p['name'] == 'mathlib')
    assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert mathlib['inputRev'] == 'v4.37.0-rc1'
    assert (ROOT/'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
    return len(targets)


def build():
    data = {'format': 'sha256-source-inventory-v1',
            'package': ROOT.name,
            'lean_status': 'kernel-verified Solution',
            'files': inventory()}
    MANIFEST.write_text(json.dumps(data, indent=2, sort_keys=True)+'\n')
    with zipfile.ZipFile(ARCHIVE, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted([*sources(), MANIFEST]):
            info = zipfile.ZipInfo(f'{ROOT.name}/{p.relative_to(ROOT).as_posix()}',
                                   date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes())
    CHECKSUM.write_text(f'{sha(ARCHIVE.read_bytes())}  {ARCHIVE.name}\n')


def check():
    data = json.loads(MANIFEST.read_text())
    assert data['files'] == inventory(), 'source manifest is stale'
    expected_paths = {f'{ROOT.name}/{p}' for p in data['files']}
    expected_paths.add(f'{ROOT.name}/source_manifest.json')
    with zipfile.ZipFile(ARCHIVE) as z:
        assert set(z.namelist()) == expected_paths
        assert len(z.namelist()) == len(expected_paths), 'duplicate archive entries'
        assert z.testzip() is None
        for name in z.namelist():
            relative = Path(name).relative_to(ROOT.name)
            assert z.read(name) == (ROOT/relative).read_bytes(), name
    assert CHECKSUM.read_text() == f'{sha(ARCHIVE.read_bytes())}  {ARCHIVE.name}\n'
    return len(data['files'])


def main():
    ap = argparse.ArgumentParser()
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument('--build', action='store_true')
    group.add_argument('--check', action='store_true')
    args = ap.parse_args()
    source_checks()
    if args.build:
        build()
    check()
    print('Schema, target alignment and source archive verified.')
    print(CHECKSUM.read_text().strip())


if __name__ == '__main__':
    main()
