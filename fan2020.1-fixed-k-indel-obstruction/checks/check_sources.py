#!/usr/bin/env python3
from pathlib import Path
import json,re
ROOT=Path(__file__).resolve().parents[1]
D=ROOT/'lean/palomar/IndelSpectra'
ch=(D/'Challenge.lean').read_text(); sol=(D/'Solution.lean').read_text()
def sigs(s):
 return {m.group(1):m.group(0).split(':= by')[0].strip() for m in re.finditer(r'^theorem\s+(\w+)[\s\S]*?:= by',s,re.M)}
a,b=sigs(ch),sigs(sol)
assert a==b
cfg=json.loads((D/'comparator.json').read_text())
assert set(cfg['theorem_names'])=={'IndelSpectraChallenge.'+n for n in a}
# Comparator definition_names permits changed bodies only for definition holes.
# Our definitions are copied exactly and contain no holes.
assert cfg['definition_names']==[]
for p in list((ROOT/'lean/IndelSpectra').glob('*.lean'))+[D/'Solution.lean']:
 s=p.read_text()
 s=re.sub(r'/\-[\s\S]*?\-/','',s)
 s=re.sub(r'--[^\n]*','',s)
 assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',s),p
assert ch.count('\n  sorry\n')==len(a)
def block(s): return s[s.index('noncomputable section'):s.index('variable {Ω : Type*}')]
assert block(ch)==block(sol)
print(json.dumps({'status':'PASS','matched_targets':len(a),'solution_holes':0,'challenge_holes':len(a),'lean_compiled':False},indent=2))
