#!/usr/bin/env python3
"""Source-level interface checks only; not Lean elaboration or kernel replay."""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parents[1]
targets = json.loads((root / 'scripts/targets.json').read_text())
challenge = (root / 'palomar/SwitchingPruning/Challenge.lean').read_text()
solution = (root / 'palomar/SwitchingPruning/Solution.lean').read_text()
defs = (root / 'SwitchingPruning/Defs.lean').read_text()

def clean(text):
    return re.sub(r'--[^\n]*', '', re.sub(r'/-[\s\S]*?-/', '', text))

def header(text, name):
    match = re.search(r'^theorem ' + name + r'\b[\s\S]*?(?= := by)', text, re.M)
    assert match, name
    return ' '.join(match.group(0).split())

assert re.findall(r'^import (.+)$', challenge, re.M) == ['SwitchingPruning.Defs']
assert re.findall(r'^import (.+)$', solution, re.M) == ['SwitchingPruning.Main']
context = 'variable {n m : ℕ} (G : CubicGraph n m)'
assert context in challenge and context in solution
assert not re.search(r'\b(?:theorem|lemma|axiom|opaque|sorry|admit)\b', clean(defs))
for target in targets:
    name = target['name']
    src = (root / 'SwitchingPruning' / (target['module'] + '.lean')).read_text()
    assert header(src, name) == header(challenge, name) == header(solution, name), name
for path in [*sorted((root / 'SwitchingPruning').glob('*.lean')),
             root / 'palomar/SwitchingPruning/Solution.lean']:
    assert not re.search(r'\b(?:sorry|admit|axiom|opaque)\b', clean(path.read_text())), path
assert len(re.findall(r'\bsorry\b', clean(challenge))) == len(targets)
config = json.loads((root / 'palomar/SwitchingPruning/comparator.json').read_text())
assert config['theorem_names'] == ['SwitchingPruningChallenge.' + t['name'] for t in targets]
print(json.dumps({'targets': len(targets), 'matching_headers': True,
                  'challenge_imports_theorem_free_definitions_only': True,
                  'proof_holes_outside_challenge': 0,
                  'definitions_sha256': hashlib.sha256(defs.encode()).hexdigest(),
                  'lean_compiled': False, 'comparator_run': False}, indent=2))
