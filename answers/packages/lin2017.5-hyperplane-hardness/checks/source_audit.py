#!/usr/bin/env python3
"""Static correspondence check; deliberately does not claim Lean elaboration."""
from pathlib import Path
import json,re
P=Path(__file__).resolve().parents[1]
L=P/'lean'; F=L/'palomar/HyperplaneHardness'
c=(F/'Challenge.lean').read_text();s=(F/'Solution.lean').read_text()
config=json.loads((F/'comparator.json').read_text())
names=[x.rsplit('.',1)[1] for x in config['theorem_names']]
def sig(text,name):
 a=text.index('theorem '+name+' ');b=text.index(' := by',a)
 return text[a:b]
for name in names:
 assert sig(c,name)==sig(s,name),name
 matches=[]
 for f in (L/'HyperplaneHardness').glob('*.lean'):
  t=f.read_text()
  if 'theorem '+name+' ' in t:matches.append(sig(t,name))
 assert len(matches)==1 and matches[0]==sig(c,name),name
for f in list((L/'HyperplaneHardness').glob('*.lean'))+[F/'Solution.lean']:
 t=f.read_text()
 assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',t),f
assert c.count('  sorry')==len(names)
# Compare independent definitions, ignoring only import and namespace spelling.
def prefix(t):
 t=t.split('theorem '+names[0]+' ')[0]
 t=t.replace('import HyperplaneHardness.Reduction','import Mathlib')
 return t.strip()
assert prefix(c)==prefix(s)
assert 'import HyperplaneHardness' not in c
print(json.dumps({'targets':len(names),'library_solution_holes':0,
 'independent_challenge_definitions':True,'literal_statement_alignment':True,
 'lean_compiled':False,'comparator_run':False},indent=2))
