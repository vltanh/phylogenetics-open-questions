#!/usr/bin/env python3
"""Static checks only; this is not Lean elaboration or a runtime axiom audit."""
from pathlib import Path
import re, subprocess, sys
L=Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(L/'scripts/sync_targets.py'),'--check'],check=True)
files=list((L/'AffiliationMoments').glob('*.lean'))+[L/'palomar/AffiliationMoments/Solution.lean']
for p in files:
    s=p.read_text()
    s=re.sub(r'/\-.*?\-/','',s,flags=re.S)
    s=re.sub(r'--[^\n]*','',s)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',s),str(p)
challenge=(L/'palomar/AffiliationMoments/Challenge.lean').read_text()
assert re.findall(r'(?m)^import (.+)$',challenge)==['Mathlib']
print(f'Static source scan passed for {len(files)} library/Solution files; no kernel checking performed')
