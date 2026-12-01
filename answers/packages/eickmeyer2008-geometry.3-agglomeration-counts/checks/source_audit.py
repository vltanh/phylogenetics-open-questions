#!/usr/bin/env python3
"""Reproducible source checks only: does not compile or elaborate Lean."""
from pathlib import Path
import importlib.util
import json
import re
import sys
import yaml
import jsonschema

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
PAL = LEAN / 'palomar/NJConeCounts'
spec = importlib.util.spec_from_file_location('sync', LEAN / 'scripts/sync_challenge.py')
sync = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sync)
for name, expected in sync.outputs().items():
    assert (PAL / name).read_text() == expected, f'Stale definitions/signature/config: {name}'


def without_comments(source):
    # Nested Lean block comments and line comments; sufficient for these sources.
    output = []
    i = depth = 0
    while i < len(source):
        if source.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and source.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif source.startswith('--', i):
            end = source.find('\n', i)
            i = len(source) if end < 0 else end
        else:
            output.append(source[i])
            i += 1
    assert depth == 0
    return ''.join(output)

challenge = (PAL / 'Challenge.lean').read_text()
solution = (PAL / 'Solution.lean').read_text()
imports = re.findall(r'(?m)^import\s+(\S+)', challenge)
assert imports == ['Mathlib'], imports
assert 'Challenge' not in '\n'.join(re.findall(r'(?m)^import.*', solution))
assert len(re.findall(r'\bsorry\b', without_comments(challenge))) == len(sync.TARGETS) == 27
for path in list((LEAN / 'NJConeCounts').glob('*.lean')) + [PAL / 'Solution.lean']:
    code = without_comments(path.read_text())
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by)\b', code), path

metadata = yaml.safe_load((PAL / 'formalization.yaml').read_text())
schema = json.loads((ROOT / 'checks/formalization-v0.4.schema.json').read_text())
jsonschema.validate(metadata, schema)
assert metadata['version'] == 'v0.4'
assert metadata['status']['sorry_count'] == 0
assert 'not been run' in metadata['review']['notes']
names = ['NJConeCountsChallenge.' + t['name'] for t in sync.TARGETS]
comparator = json.loads((PAL / 'comparator.json').read_text())
assert comparator['theorem_names'] == names
assert [x['lean'] for x in metadata['alignment']['statements']] == names
assert set(comparator['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
assert comparator['enable_nanoda'] is True
assert (LEAN / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
manifest = json.loads((LEAN / 'lake-manifest.json').read_text())
mathlib = next(x for x in manifest['packages'] if x['name'] == 'mathlib')
assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert mathlib['inputRev'] == 'v4.37.0-rc1'
counting = (LEAN / 'NJConeCounts/Counting.lean').read_text()
assert '(root_decomposition : RawTrace k E ≃ Σ r, RootSchedule' in counting
assert 'fixed\\_topology\\_cone\\_count' in (ROOT / 'docs/paper.tex').read_text()
for rel in ['README.md', 'docs/VERIFICATION.md', 'PALOMAR_SUBMISSION.md']:
    text = (ROOT / rel).read_text()
    assert 'uncompiled' in text and 'Partial' in text, rel
for path in list((ROOT / 'src').glob('*.py')) + list((ROOT / 'checks').glob('*.py')) + list((LEAN / 'scripts').glob('*.py')):
    assert not re.search(r'/(workspace|home|tmp)/', path.read_text()), path
modules = {x.stem for x in (LEAN / 'NJConeCounts').glob('*.lean')} | {'Solution'}
audit = (LEAN / 'scripts/Audit.lean').read_text()
assert set(re.findall(r'(?m)^import all NJConeCounts\.(\w+)$', audit)) == modules
for name in names:
    assert '``' + name in audit
print('PASS: independent definitions and 27 exact Challenge/Solution signatures')
print('PASS: no library/Solution proof holes or custom axioms in source')
print('PASS: official v0.4 schema, target alignment, pinned dependencies, portable paths')
print('NOT RUN: Lean elaboration, kernel audit, Comparator, NanoDa, external submission')
