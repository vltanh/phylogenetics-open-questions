#!/usr/bin/env python3
"""Static source/statement check. Does not claim Lean elaboration or kernel checking."""
from pathlib import Path
import json,re
root=Path(__file__).resolve().parents[1]
base=root/'palomar/TripletStar'
challenge=(base/'Challenge.lean').read_text()
solution=(base/'Solution.lean').read_text()
def headers(s):
    return {name:re.sub(r'\s+',' ',body).strip() for name,body in
            re.findall(r'theorem\s+(\w+)\s+(.*?)\s*:=\s*by',s,re.S)}
a,b=headers(challenge),headers(solution)
assert a==b and len(a)==18
cfg=json.loads((base/'comparator.json').read_text())
assert set(cfg['theorem_names'])=={'TripletStarChallenge.'+n for n in a}
assert 'public import TripletStar.Defs' in challenge
assert 'TripletStar.Main' not in challenge and 'TripletStar.Replication' not in challenge
for f in (root/'TripletStar').glob('*.lean'):
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',f.read_text()),f
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',solution)
assert len(re.findall(r'\bsorry\b',challenge))==18
print('PASS: 18 Challenge/Solution statement headers agree; canonical pure definitions;')
print('      no proof placeholders/custom axioms/native_decide in proof modules or Solution.')
print('NOT RUN: Lean elaboration, kernel/axiom audit, NanoDa or Comparator.')
