#!/usr/bin/env python3
"""Metadata, pin, source/interface and inventory checks; never compile Lean."""
from pathlib import Path
import json, subprocess, sys
import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
meta = yaml.safe_load((ROOT/'lean/palomar/ReverseIndices/formalization.yaml').read_text())
schema = json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
jsonschema.validate(meta, schema)
targets = json.loads((ROOT/'lean/scripts/targets.json').read_text())
assert [r['declaration'] for r in meta['status']['main_results']] == [
    'ReverseIndices.' + t['name'] for t in targets]
for result in meta['status']['main_results']:
    assert (ROOT/result['file']).is_file(), result
toolchain = (ROOT/'lean/lean-toolchain').read_text().strip()
assert toolchain == 'leanprover/lean4:v4.37.0-rc1', toolchain
manifest = json.loads((ROOT/'lean/lake-manifest.json').read_text())
mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
assert mathlib['inputRev'] == 'v4.37.0-rc1', mathlib
assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8', mathlib
subprocess.run([sys.executable, str(ROOT/'lean/scripts/sync_interfaces.py'), '--check'], check=True)
print('v0.4 schema, target inventory and pinned dependencies: PASS')
