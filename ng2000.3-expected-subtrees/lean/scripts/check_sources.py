#!/usr/bin/env python3
"""Static package checks; deliberately does not execute Lean or claim kernel verification."""
from pathlib import Path
import json,re
root=Path(__file__).resolve().parents[1]
base=root/'ExpectedSubtrees'
pal=root/'palomar/ExpectedSubtrees'
challenge=(pal/'Challenge.lean').read_text()
solution=(pal/'Solution.lean').read_text()
assert challenge.startswith((base/'Defs.lean').read_text())
assert 'import ExpectedSubtrees.Challenge' not in solution
cfg=json.loads((pal/'comparator.json').read_text())
for name in cfg['theorem_names']:
 name=name.rsplit('.',1)[1]
 def signature(text):
  m=re.search(r'^theorem '+name+r'\b(.*?) := by',text,re.M|re.S)
  assert m,name
  return ' '.join(m.group(1).split())
 assert signature(challenge)==signature(solution),name
for p in root.rglob('*.lean'):
 text=p.read_text()
 assert text.splitlines()[0]=='module',p
 if p.name!='Challenge.lean':
  # Remove block and line comments before looking for proof admissions.
  code=re.sub(r'/\-.*?\-/','',text,flags=re.S)
  code=re.sub(r'--[^\n]*','',code)
  assert not re.search(r'\b(sorry|admit|axiom)\b',code),p
assert (root/'formalization.yaml').read_bytes()==(pal/'formalization.yaml').read_bytes()
print(json.dumps({'matching_targets':len(cfg['theorem_names']),'copied_definitions':'identical','proof_admissions':0,'custom_axioms':0,'module_headers':'all present','lean_compiled':False},indent=2))
