#!/usr/bin/env python3
"""Check source packaging and statement alignment, without invoking Lean."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys
import zipfile

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]

def without_comments(source):
    # Lean block comments nest. This scanner also drops ordinary line comments.
    result = []
    i = 0
    depth = 0
    while i < len(source):
        if source.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and source.startswith('-/', i):
            depth -= 1
            i += 2
        elif not depth and source.startswith('--', i):
            i = source.find('\n', i)
            if i < 0:
                break
        else:
            if not depth:
                result.append(source[i])
            i += 1
    assert depth == 0, 'Unclosed block comment'
    return ''.join(result)

subprocess.run([sys.executable, str(ROOT/'lean/scripts/package_targets.py'), '--check'], check=True)
proofs = list((ROOT/'lean/HomologyInstability').glob('*.lean'))
proofs += [ROOT/'lean/palomar/HomologyInstability/Solution.lean']
for path in proofs:
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', without_comments(path.read_text())), path

palomar = ROOT/'lean/palomar/HomologyInstability'
metadata = yaml.safe_load((palomar/'formalization.yaml').read_text())
schema = json.loads((ROOT/'checks/formalization.schema.json').read_text())
jsonschema.validate(metadata, schema)
config = json.loads((palomar/'comparator.json').read_text())
assert {s['lean'] for s in metadata['alignment']['statements']} == set(config['theorem_names'])
assert all(s['status'] == 'proof-draft' for s in metadata['alignment']['statements'])
assert metadata['status']['sorry_count'] == 0

manifest = json.loads((ROOT/'submission-manifest.json').read_text())
for name, digest in manifest['files'].items():
    assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
with zipfile.ZipFile(ROOT/'submission.zip') as archive:
    expected = set(manifest['files']) | {'submission-manifest.json'}
    assert set(archive.namelist()) == {ROOT.name+'/'+name for name in expected}
    for name in expected:
        assert archive.read(ROOT.name+'/'+name) == (ROOT/name).read_bytes(), name
print('PASS: no admissions in proof sources; v0.4 schema; 16 targets; exact archive/source parity.')
print('NOT RUN: Lean compilation, kernel/axiom audit, Comparator, NanoDa, external Palomar submission.')
