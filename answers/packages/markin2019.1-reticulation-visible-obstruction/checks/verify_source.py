#!/usr/bin/env python3
"""Source-structure checks only. Does not compile or certify Lean elaboration."""
from pathlib import Path
import json,re,subprocess,sys
R=Path(__file__).resolve().parents[1];L=R/'lean';P=L/'palomar/VisibleObstruction'
subprocess.run([sys.executable,str(L/'scripts/sync_challenge_defs.py'),'--check'],check=True)
C=(P/'Challenge.lean').read_text();S=(P/'Solution.lean').read_text()
conf=json.loads((P/'comparator.json').read_text())

def headers(s):
    out={}
    for m in re.finditer(r'^theorem (\w+)\b',s,re.M):
        end=s.index(':= by',m.start());out[m.group(1)]=s[m.start():end].strip()
    return out
hC,hS=headers(C),headers(S)
assert hC==hS,'Challenge/Solution target signatures differ'
assert set(hC)=={x.rsplit('.',1)[1] for x in conf['theorem_names']}
assert len(C.splitlines())<=1000 and len(C.encode())<=100*1024
assert re.findall(r'^(?:public )?import ([\w.]+)',C,re.M)==['Mathlib']
assert len(re.findall(r'\bsorry\b',C))==len(hC)
for p in L.rglob('*.lean'):
    t=p.read_text();assert t.startswith('module\n'),(p,'missing module header')
    if p.name=='Challenge.lean':continue
    # Drop block and line comments before checking proof admissions.
    t=re.sub(r'/\-.*?\-/','',t,flags=re.S);t=re.sub(r'--[^\n]*','',t)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',t),(p,'proof admission')
for p in [L/'VisibleObstruction/Defs.lean',L/'VisibleObstruction/OrchardDefs.lean']:
    assert not re.search(r'^\s*(theorem|lemma)\s',p.read_text(),re.M),(p,'research result in definitions')
assert (L/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
manifest=json.loads((L/'lake-manifest.json').read_text())
mathlib=next(x for x in manifest['packages'] if x['name']=='mathlib')
assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
print(f'PASS: {len(hC)} matching targets; standalone Challenge; no library/Solution admissions; exact dependency pins')
print('NOT RUN: Lean elaboration, kernel, axiom audit, Comparator, NanoDa')
