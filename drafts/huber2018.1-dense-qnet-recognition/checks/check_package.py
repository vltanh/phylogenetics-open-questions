#!/usr/bin/env python3
"""Source/package checks only. This does not run Lean, Comparator or NanoDa."""
from pathlib import Path
import ast
import importlib.util
import json
import re
import sys
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
spec = importlib.util.spec_from_file_location('submission_sync', LEAN / 'scripts/sync_submission.py')
sync = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sync)
for path, expected in sync.artifacts().items():
    assert path.read_text() == expected, f'Stale independent artifact: {path}'


def uncomment(text):
    text = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)


proofs = list((LEAN / 'DenseQnet').glob('*.lean')) + [LEAN / 'palomar/DenseQnet/Solution.lean']
for path in proofs:
    text = uncomment(path.read_text())
    assert not re.search(r'\b(?:sorry|admit|sorryAx)\b', text), path
    assert not re.search(r'^\s*(?:axiom|opaque)\s', text, re.M), path

for name in ('Challenge', 'Solution'):
    text = (LEAN / f'palomar/DenseQnet/{name}.lean').read_text()
    imports = re.findall(r'^import (.*)$', text, re.M)
    assert imports == ['Mathlib'], (name, imports)

cfg = json.loads((LEAN / 'palomar/DenseQnet/comparator.json').read_text())
assert cfg['theorem_names'] == ['DenseQnetChallenge.' + n for n in sync.TARGETS]
for name in sync.TARGETS:
    for module in ('Challenge', 'Solution'):
        text = (LEAN / f'palomar/DenseQnet/{module}.lean').read_text()
        assert re.search(r'^theorem ' + re.escape(name) + r'\b', text, re.M), (module, name)
meta = yaml.safe_load((LEAN / 'palomar/DenseQnet/formalization.yaml').read_text())
schema = json.loads((ROOT / 'checks/formalization-v0.4.schema.json').read_text())
jsonschema.Draft7Validator(schema).validate(meta)
assert meta['status']['sorry_count'] == meta['status']['sorry_in_definitions'] == 0
assert (LEAN / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
manifest = json.loads((LEAN / 'lake-manifest.json').read_text())
assert all(re.fullmatch(r'[0-9a-f]{40}', p['rev']) for p in manifest['packages'])
for path in (ROOT / 'checks').glob('*.py'):
    ast.parse(path.read_text(), filename=str(path))

sys.path.insert(0, str(ROOT / 'checks'))
from recognize import from_json, recognize, Reject
example = json.loads((ROOT / 'checks/example.json').read_text())
taxa, table = from_json(example)
answer = recognize(taxa, table)
assert answer.as_json()['status'] == 'accept'
malformed = json.loads(json.dumps(example))
record = next(q for q in malformed['qnets'] if q['kind'] == 'split')
record['cycles'] = ['false', True]
try:
    from_json(malformed)
except Reject:
    pass
else:
    raise AssertionError('Non-boolean triangle flag accepted')

print(json.dumps({'source_files_without_admissions': len(proofs),
                  'independent_submission_imports': 'Mathlib only',
                  'comparator_targets': len(sync.TARGETS),
                  'challenge_holes': len(re.findall(r'\bsorry\b', uncomment((LEAN / 'palomar/DenseQnet/Challenge.lean').read_text()))),
                  'metadata_schema': 'v0.4 valid', 'example': 'accepted',
                  'malformed_flag': 'rejected', 'lean_compiled': False}, indent=2))
