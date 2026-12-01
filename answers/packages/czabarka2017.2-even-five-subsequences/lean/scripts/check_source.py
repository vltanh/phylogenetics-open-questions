#!/usr/bin/env python3
"""Source-only integrity checks, not Lean compilation."""
from pathlib import Path
import re, subprocess, json, sys
R=Path(__file__).resolve().parents[1]

def uncomment(s):
    out=[]; i=0; depth=0
    while i<len(s):
        if s.startswith('/-',i):depth+=1;i+=2
        elif depth and s.startswith('-/',i):depth-=1;i+=2
        elif depth:i+=1
        elif s.startswith('--',i):
            j=s.find('\n',i); i=(len(s) if j<0 else j)
        else:out.append(s[i]);i+=1
    assert depth==0
    return ''.join(out)

subprocess.run([sys.executable,str(R/'scripts/sync.py'),'--check'],check=True)
cfg=json.loads((R/'palomar/EvenFive/comparator.json').read_text())
challenge=uncomment((R/'palomar/EvenFive/Challenge.lean').read_text())
assert len(re.findall(r'\bsorry\b',challenge))==len(cfg['theorem_names'])==14
assert re.findall(r'^import (.+)$',challenge,re.M)==['Mathlib']
for p in list((R/'EvenFive').glob('*.lean'))+[R/'palomar/EvenFive/Solution.lean']:
    s=uncomment(p.read_text())
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',s),p
assert (R/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
assert '31ce06eaadf4a200c0e1407c5f10953cf606b8f8' in (R/'lakefile.toml').read_text()
print('source check passed: 14 exact targets; no proof-library holes; Lean not executed')
