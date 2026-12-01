#!/usr/bin/env python3
"""Static correspondence checks only. This script does not compile Lean."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT/'lean'
NS = 'SparseInsertion'
ENTRY = LEAN/'palomar'/NS

def strip_comments(text):
    text = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)

def header(text, name):
    m = re.search(r'(?m)^theorem '+re.escape(name)+r'\b[\s\S]*?(?=\s*:=)', text)
    if not m:
        raise AssertionError('Missing statement '+name)
    return ' '.join(m.group().split())

definitions = (LEAN/NS/'Defs.lean').read_text()
challenge = (ENTRY/'Challenge.lean').read_text()
solution = (ENTRY/'Solution.lean').read_text()
source = (LEAN/NS/'Main.lean').read_text()
targets = json.loads((ENTRY/'targets.json').read_text())
config = json.loads((ENTRY/'comparator.json').read_text())
assert challenge.startswith(definitions+'\n'), 'Challenge definitions drifted'
assert re.findall(r'(?m)^import\s+(.+)', challenge) == ['Mathlib']
assert config['theorem_names'] == [NS+'Challenge.'+t['name'] for t in targets]
assert config['permitted_axioms'] == ['propext','Quot.sound','Classical.choice']
for target in targets:
    h = ' '.join(target['statement'].split())
    assert header(source,target['name']) == h
    assert header(challenge,target['name']) == h
    assert header(solution,target['name']) == h
    assert 'exact '+NS+'.'+target['name']+' ' in solution

proof_files = sorted((LEAN/NS).glob('*.lean')) + [ENTRY/'Solution.lean']
for path in proof_files:
    clean = strip_comments(path.read_text())
    bad = re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',clean)
    assert not bad, (path, bad.group() if bad else '')
assert len(re.findall(r'\bsorry\b', strip_comments(challenge))) == len(targets)
audit = (LEAN/'scripts'/'Audit.lean').read_text()
public = re.findall(r'(?m)^(?:theorem|lemma)\s+(\w+)', source)
for name in public:
    assert '#print axioms '+NS+'.'+name+'\n' in audit
print(f'PASS: {len(targets)} synchronized independent targets; {len(public)} library audit entries; no proof admissions.')
print('Static source checks only: Lean, kernel, Comparator and NanoDa were not run.')
