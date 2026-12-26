#!/usr/bin/env python3
"""Check every original target/model, all Lean source hashes, pins and v0.4 metadata."""
from pathlib import Path
import hashlib
import json
import re
import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
PAL = LEAN / 'palomar/DependentQuartets'


def uncomment(s):
    return re.sub(r'--[^\n]*', '', re.sub(r'/\-.*?\-/', '', s, flags=re.S))


def headers(s):
    s = uncomment(s)
    h = {k: ' '.join(v.split()) for k, v in re.findall(
        r'(?ms)^theorem ([\w.]+)(.*?)(?=:=\s*(?:by\b|DependentQuartets\.))', s)}
    assert len(h) == len(re.findall(r'(?m)^theorem ', s))
    assert all('theorem ' not in v for v in h.values())
    return h


fidelity = json.loads((ROOT / 'checks/target-fidelity.json').read_text())
assert fidelity['original_public_theorem_headers_preserved'] == 10
assert fidelity['submission_target_headers_preserved'] == 10
for entry in fidelity['original_files']:
    p = ROOT / entry['file']
    assert hashlib.sha256(p.read_bytes()).hexdigest() == entry['sha256'], p
    assert headers(p.read_text()) == entry['theorem_headers'], p
    assert {k: ''.join(v.split()) for k, v in entry['theorem_headers'].items()} == {
        k: ''.join(v.split()) for k, v in entry['original_theorem_headers'].items()}, p
for entry in fidelity['original_and_current_configuration']['files']:
    assert hashlib.sha256((ROOT / entry['file']).read_bytes()).hexdigest() == entry['current_sha256']
    assert entry['original_sha256'] == entry['current_sha256']
expected = json.loads((ROOT / 'checks/lean-source-sha256.json').read_text())
actual = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
          for p in LEAN.rglob('*.lean') if '.lake' not in p.relative_to(LEAN).parts}
assert actual == expected
bounds = (LEAN / 'DependentQuartets/Bounds.lean').read_text()
challenge = (PAL / 'Challenge.lean').read_text()
solution = (PAL / 'Solution.lean').read_text()
assert headers(bounds) == headers(challenge) == headers(solution)
shared = lambda s: s.split('-- BEGIN SHARED DEFINITIONS\n', 1)[1].split('-- END SHARED DEFINITIONS', 1)[0]
defs = (LEAN / 'DependentQuartets/Defs.lean').read_text()
original_defs = next(x for x in fidelity['original_files'] if x['file'] == 'lean/DependentQuartets/Defs.lean')
assert hashlib.sha256(defs.replace('«λ»', 'λ').encode()).hexdigest() == original_defs['original_sha256']
assert shared(defs) == shared(challenge)
assert len(re.findall(r'(?m)^def ', shared(defs))) == 19
assert re.findall(r'^public import (.+)$', challenge, re.M) == ['Mathlib']
assert len(re.findall(r'\bsorry\b', uncomment(challenge))) == 10
for p in [*(LEAN / 'DependentQuartets').glob('*.lean'), PAL / 'Solution.lean']:
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|opaque)\b', uncomment(p.read_text())), p
config = json.loads((PAL / 'comparator.json').read_text())
assert set(config['theorem_names']) == {'DependentQuartetsChallenge.' + name for name in headers(bounds)}
assert len(config['theorem_names']) == 10 and config['enable_nanoda'] is True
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
print('PASS: 10 original targets, 19 independent copied definitions, every Lean source hash, unchanged original pins/configuration, proof hygiene and v0.4 schema')
