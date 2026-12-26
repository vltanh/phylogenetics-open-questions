#!/usr/bin/env python3
"""Static package audit. Does not compile Lean or claim kernel acceptance."""
from pathlib import Path
import json,re
root=Path(__file__).resolve().parent.parent
challenge=(root/'palomar/DegreeFour/Challenge.lean').read_text()
solution=(root/'palomar/DegreeFour/Solution.lean').read_text()
defs=(root/'DegreeFour/Defs.lean').read_text()
begin,end='-- BEGIN SHARED DEFINITIONS','-- END SHARED DEFINITIONS'
def block(s):return s[s.index(begin):s.index(end)+len(end)]
assert block(challenge)==block(defs),'Challenge definitions differ'
assert challenge.startswith('import Mathlib\n'), 'Challenge must be independent'
def code(s):
 return re.sub(r'--[^\n]*','',re.sub(r'/\-.*?\-/','',s,flags=re.S))
for p in (root/'DegreeFour').glob('*.lean'):
 s=p.read_text()
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',code(s)),p
assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',code(solution))
cfg=json.loads((root/'palomar/DegreeFour/comparator.json').read_text())
for qualified in cfg['theorem_names']:
 name=qualified.split('.')[-1]
 pattern=r'(?m)^theorem '+name+r'\b[\s\S]*? := by'
 c=re.search(pattern,challenge);s=re.search(pattern,solution)
 assert c and s and c.group()==s.group(),qualified
assert len(re.findall(r'\bsorry\b',challenge))==len(cfg['theorem_names'])
print(f"PASS: {len(cfg['theorem_names'])} identical target statements; independent copied definitions; admission-free source drafts")
print('Lean compilation, axiom evaluation, Comparator, and NanoDa have NOT been run.')
