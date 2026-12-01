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
def erase_proofs(s):
 declarations=list(re.finditer(r'^(?:theorem|lemma|def|abbrev|structure|namespace|end|noncomputable section|variable|open|section)\b',s,re.M))
 pieces=[]; cursor=0
 for i,d in enumerate(declarations):
  if not re.match(r'(?:theorem|lemma)\b',s[d.start():]): continue
  end=declarations[i+1].start() if i+1<len(declarations) else len(s)
  statement=s[d.start():end]
  pieces.extend([s[cursor:d.start()],statement[:statement.index(':= by')]+':= PROOF\n'])
  cursor=end
 pieces.append(s[cursor:])
 result=''.join(pieces)
 result=re.sub(r'/\-[\s\S]*?\-/','',result)
 result=re.sub(r'--[^\n]*','',result)
 return re.sub(r'\s+',' ',result).strip()
assert erase_proofs(ch)==erase_proofs(sol), 'Definitions or declaration order differ'
assert 'import IndelSpectra.' not in ch and 'import IndelSpectra.' not in sol
print(json.dumps({'status':'PASS','matched_targets':len(a),'solution_holes':0,'challenge_holes':len(a),'lean_compiled':False},indent=2))
