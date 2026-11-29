#!/usr/bin/env python3
"""Check copied definitions and exact Challenge/Solution theorem signatures."""
from pathlib import Path
import json,re
root=Path(__file__).resolve().parents[1]
base=root/'palomar/TripletPareto'
c=(base/'Challenge.lean').read_text();s=(base/'Solution.lean').read_text()
assert c.startswith((root/'TripletPareto/Defs.lean').read_text())
assert 'import TripletPareto.Challenge' not in s
cfg=json.loads((base/'comparator.json').read_text())
for full in cfg['theorem_names']:
 name=full.rsplit('.',1)[1]
 pattern=r'theorem '+name+r'\b(.*?) := by'
 assert re.search(pattern,c,re.S).group(1)==re.search(pattern,s,re.S).group(1),name
for path in (root/'TripletPareto').glob('*.lean'):
 assert not re.search(r'\b(sorry|axiom|native_decide)\b',path.read_text()),path
print('PASS: identical definitions and theorem signatures; Solution independent; no proof holes')
