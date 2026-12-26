#!/usr/bin/env python3
"""Static statement comparison only; does not elaborate or execute Lean."""
from pathlib import Path
import json,re
root=Path(__file__).resolve().parents[1]
base=root/'palomar/MRPRF'
challenge=(base/'Challenge.lean').read_text();solution=(base/'Solution.lean').read_text()
def headers(s):
    return {name:re.sub(r'\s+',' ',body).strip() for name,body in
            re.findall(r'theorem\s+(\w+)\s+(.*?)\s*:=\s*by',s,re.S)}
a,b=headers(challenge),headers(solution)
assert a==b and len(a)==13
cfg=json.loads((base/'comparator.json').read_text())
assert set(cfg['theorem_names'])=={'MRPRFChallenge.'+n for n in a}
imports=re.findall(r'^import (.+)$',challenge,re.M)
assert imports==['MRPRF.Defs'],imports
for f in (root/'MRPRF').glob('*.lean'):
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',f.read_text()),f
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',solution)
assert len(re.findall(r'\bsorry\b',challenge))==13
print('PASS: 13 identical Challenge/Solution headers; canonical definitions-only Challenge;')
print('      no proof placeholders, custom axioms, or native_decide in proof modules/Solution.')
print('NOT RUN: Lean elaboration, kernel/axiom audit, NanoDa or Comparator.')
