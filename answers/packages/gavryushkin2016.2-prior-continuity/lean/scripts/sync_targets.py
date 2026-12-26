#!/usr/bin/env python3
"""Rebuild/compare independent replay and Challenge from canonical source.
This is a source alignment check, not Lean elaboration.
"""
from pathlib import Path
import argparse,json,re
root=Path(__file__).resolve().parents[1]
source=(root/'PriorContinuity/Main.lean').read_text()
entries=[];spans=[]
for m in re.finditer(r'(?m)^theorem (\w+)',source):
    a=m.start();b=source.index(' := by\n',a)+len(' := ')
    nxt=re.search(r'(?m)^(?:/--|theorem |def |abbrev |end PriorContinuity)',source[b+3:])
    e=b+3+nxt.start() if nxt else len(source)
    while e and source[e-1]=='\n':e-=1
    spans.append((b,e));entries.append(m.group(1))
challenge=source
for b,e in reversed(spans):challenge=challenge[:b]+'by\n  sorry'+challenge[e:]
def rename(s):
    return s.replace('namespace PriorContinuity','namespace PriorContinuityChallenge').replace('end PriorContinuity','end PriorContinuityChallenge')
outputs={root/'palomar/PriorContinuity/Challenge.lean':rename(challenge),
         root/'palomar/PriorContinuity/Solution.lean':rename(source)}
args=argparse.ArgumentParser();args.add_argument('--check',action='store_true');args.add_argument('--write',action='store_true');a=args.parse_args()
for p,text in outputs.items():
    if a.write:p.write_text(text)
    else:assert p.read_text()==text,str(p)+' is not synchronized'
config=json.loads((root/'palomar/PriorContinuity/comparator.json').read_text())
assert config['theorem_names']==['PriorContinuityChallenge.'+n for n in entries]
print(f'{len(entries)} target signatures; definitions and full standalone replay synchronized')
