#!/usr/bin/env python3
"""Source-only Palomar checks. Does not execute Lean or claim elaboration."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent.parent
PKG = ROOT / 'palomar' / 'EQSCherry'
config = json.loads((PKG / 'comparator.json').read_text())
challenge = (PKG / 'Challenge.lean').read_text()
solution = (PKG / 'Solution.lean').read_text()
defs = (ROOT / 'EQSCherry' / 'Defs.lean').read_text()

def shared(text):
    begin = '-- BEGIN SHARED DEFINITIONS\n'
    end = '-- END SHARED DEFINITIONS\n'
    assert text.count(begin) == text.count(end) == 1
    i = text.index(begin)
    j = text.index(end) + len(end)
    return text[i:j]

def header(text, name):
    pattern = r'(?m)^(?:@\[[^\n]+\]\s*)?theorem ' + re.escape(name) + r'\b[\s\S]*? := by'
    found = re.search(pattern, text)
    assert found, name
    return found.group()[found.group().index('theorem '):]

def without_comments(text):
    return re.sub(r'/\-[\s\S]*?\-/|--[^\n]*', '', text)

assert shared(challenge) == shared(defs), 'independent definition copy differs'
assert len(challenge.splitlines()) <= 1000
assert len(challenge.encode()) <= 100 * 1024
assert re.findall(r'(?m)^(?:public )?import (\S+)', challenge) == ['Mathlib']
assert 'import EQSCherry.Challenge' not in solution
sources = '\n'.join(f.read_text() for f in (ROOT / 'EQSCherry').glob('*.lean'))
for full in config['theorem_names']:
    assert full.startswith('EQSCherryChallenge.')
    name = full.removeprefix('EQSCherryChallenge.')
    assert header(challenge, name) == header(solution, name) == header(sources, name), name
assert len(set(config['theorem_names'])) == len(config['theorem_names'])
assert len(re.findall(r'\bsorry\b', without_comments(challenge))) == len(config['theorem_names'])
lean_files = sorted(ROOT.rglob('*.lean'))
for path in lean_files:
    if '.lake' in path.parts:
        continue
    text = path.read_text()
    assert text.splitlines()[0] == 'module', path
    code = without_comments(text)
    assert not re.search(r'(?m)^\s*(?:unsafe\s+)?axiom\b', code), path
    if path != PKG / 'Challenge.lean':
        assert not re.search(r'\b(?:sorry|admit)\b', code), path
print(json.dumps({
    'targets': len(config['theorem_names']),
    'challenge_lines': len(challenge.splitlines()),
    'challenge_bytes': len(challenge.encode()),
    'shared_definitions_match': True,
    'all_target_headers_match': True,
    'proof_admissions': 0,
    'custom_axioms': 0,
    'module_headers': True,
    'challenge_imports_only_mathlib': True,
    'lean_compiled': False,
}, indent=2))
