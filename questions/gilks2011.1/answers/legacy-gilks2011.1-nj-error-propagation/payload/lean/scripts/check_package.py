#!/usr/bin/env python3
"""Static package checks. Does not invoke Lean, Comparator, or NanoDa."""
import json
import re
from pathlib import Path
from sync_package import NAMES, header

ROOT = Path(__file__).resolve().parents[1]
library = (ROOT/'NJError/Main.lean').read_text()
defs = (ROOT/'NJError/Defs.lean').read_text()
challenge = (ROOT/'palomar/NJError/Challenge.lean').read_text()
solution = (ROOT/'palomar/NJError/Solution.lean').read_text()

def shared(text):
    return text.split('-- BEGIN SHARED DEFINITIONS\n')[1].split('-- END SHARED DEFINITIONS')[0]

assert shared(defs) == shared(challenge), 'definition snapshot mismatch'
for name in NAMES:
    assert header(library, name) == header(challenge, name) == header(solution, name), name
for filename in ('NJError/Defs.lean', 'NJError/Main.lean', 'palomar/NJError/Solution.lean'):
    text = (ROOT/filename).read_text()
    # Strip comments before searching executable declarations or proof admissions.
    text = re.sub(r'/\*[\s\S]*?\*/', '', text)
    text = re.sub(r'/\-[\s\S]*?\-/', '', text)
    text = re.sub(r'--[^\n]*', '', text)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', text), filename
assert len(re.findall(r'\bsorry\b', challenge)) == len(NAMES)
config = json.loads((ROOT/'palomar/NJError/comparator.json').read_text())
assert config['theorem_names'] == ['NJErrorChallenge.'+n for n in NAMES]
assert config['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
assert config['enable_nanoda'] is True
manifest = json.loads((ROOT/'lake-manifest.json').read_text())
assert manifest['name'] == 'NJError'
assert next(p for p in manifest['packages'] if p['name'] == 'mathlib')['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (ROOT/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
metadata = json.loads((ROOT/'palomar/NJError/formalization.yaml').read_text())
assert metadata['version'] == 'v0.4'
assert metadata['status']['sorry_count'] == 0
assert {x['lean'].split('.')[-1] for x in metadata['alignment']['statements']} == set(NAMES)
print(f'Static checks passed: {len(NAMES)} exact signatures, shared definitions, zero proof admissions, pinned manifest.')
print('Lean, Comparator, NanoDa, and Palomar submission were not run.')
