#!/usr/bin/env python3
"""Enforce original target/model fidelity, every Lean source hash, pins and v0.4 schema."""
from pathlib import Path
import hashlib
import json
import re
import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
PAL = LEAN / 'palomar/WatermanScan'


def uncomment(s):
    return re.sub(r'--[^\n]*', '', re.sub(r'/\-.*?\-/', '', s, flags=re.S))


def normalize(s):
    return ''.join(s.replace('«prefix»', 'prefix').split())


def headers(s):
    return {k: ' '.join(v.split()) for k, v in re.findall(
        r'(?ms)^theorem ([\w.]+)(.*?)\s*:=', uncomment(s))}


fidelity = json.loads((ROOT / 'checks/target-fidelity.json').read_text())
original = fidelity['original_public_theorem_headers']
assert len(original) == fidelity['original_public_theorem_headers_preserved'] == 9
current = {}
for p in (LEAN / 'WatermanScan').glob('*.lean'):
    for name, statement in headers(p.read_text()).items():
        if name in original:
            assert name not in current
            current[name] = statement
            assert fidelity['declaration_locations'][name] == p.relative_to(ROOT).as_posix()
assert {k: normalize(v) for k, v in original.items()} == {k: normalize(v) for k, v in current.items()}
assert current == fidelity['current_public_theorem_headers']
for entry in fidelity['original_files']:
    p = ROOT / entry['file']
    assert hashlib.sha256(p.read_bytes()).hexdigest() == entry['sha256'], p
    assert headers(p.read_text()) == entry['theorem_headers']
for entry in fidelity['original_and_current_configuration']['files']:
    assert hashlib.sha256((ROOT / entry['file']).read_bytes()).hexdigest() == entry['current_sha256']
    assert entry['original_sha256'] == entry['current_sha256']
expected = json.loads((ROOT / 'checks/lean-source-sha256.json').read_text())
actual = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
          for p in LEAN.rglob('*.lean') if '.lake' not in p.relative_to(LEAN).parts}
assert actual == expected
for file in ['Challenge.lean', 'Solution.lean']:
    assert {k: normalize(v) for k, v in headers((PAL / file).read_text()).items()} == {
        k: normalize(v) for k, v in original.items()}
shared = lambda s: s.split('-- BEGIN SHARED DEFINITIONS\n', 1)[1].split('-- END SHARED DEFINITIONS', 1)[0]
defs = (LEAN / 'WatermanScan/Defs.lean').read_text()
assert normalize(defs) == normalize(fidelity['original_definition_source'])
assert hashlib.sha256(fidelity['original_definition_source'].encode()).hexdigest() == next(
    x['original_sha256'] for x in fidelity['original_files'] if x['file'].endswith('/Defs.lean'))
challenge = (PAL / 'Challenge.lean').read_text()
assert shared(defs) == shared(challenge)
assert len(re.findall(r'(?m)^def ', shared(defs))) == 14
assert len(re.findall(r'(?m)^inductive ', shared(defs))) == 1
assert len(re.findall(r'(?m)^structure ', shared(defs))) == 1
assert len(re.findall(r'(?m)^abbrev ', shared(defs))) == 1
assert re.findall(r'^public import (.+)$', challenge, re.M) == ['Mathlib']
assert len(re.findall(r'\bsorry\b', uncomment(challenge))) == 9
for p in [*(LEAN / 'WatermanScan').glob('*.lean'), PAL / 'Solution.lean']:
    assert p.read_text().startswith('module\n'), p
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|opaque)\b', uncomment(p.read_text())), p
config = json.loads((PAL / 'comparator.json').read_text())
assert set(config['theorem_names']) == {'WatermanScanChallenge.' + name for name in original}
assert len(config['theorem_names']) == 9 and config['enable_nanoda'] is True
assert set(config['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
metadata = yaml.safe_load((PAL / 'formalization.yaml').read_text())
schema = json.loads((ROOT / 'checks/schema/formalization-v0.4.schema.json').read_text())
jsonschema.Draft7Validator(schema).validate(metadata)
assert metadata['status']['sorry_count'] == 0
assert set(metadata['status']['axioms']) == set(config['permitted_axioms'])
assert {x['lean'] for x in metadata['alignment']['statements']} == set(config['theorem_names'])
assert all(x['status'] == 'proved' for x in metadata['alignment']['statements'])
assert (LEAN / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
manifest = json.loads((LEAN / 'lake-manifest.json').read_text())
assert next(x for x in manifest['packages'] if x['name'] == 'mathlib')['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
audit = (LEAN / 'scripts/Audit.lean').read_text()
modules = {'WatermanScan.' + p.stem for p in (LEAN / 'WatermanScan').glob('*.lean')} | {'WatermanScan.Solution'}
assert set(re.findall(r'^import all (.+)$', audit, re.M)) == modules
assert 'env.header.moduleNames.zip env.header.moduleData' in audit
print('PASS: nine original targets, fourteen independent copied definitions and original path/program types, every Lean source hash, unchanged original pins/configurations, all-module audit imports, proof hygiene and v0.4 schema')
