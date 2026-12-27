#!/usr/bin/env python3
"""Verify the independent definition chain and the library and Solution sources."""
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
assert len(re.findall(r'\bsorry\b',challenge))==len(cfg['theorem_names'])
def imports(text):
    return re.findall(r'^\s*(?:public\s+)?import\s+([^\n]+)', text, re.M)

folder = R/'palomar/EvenFive'
statements = {'EvenFive.' + p.stem: p for p in folder.glob('Statement*.lean')}
assert imports(challenge) == ['EvenFive.StatementSelections']
pending = imports(challenge)
seen = set()
while pending:
    module = pending.pop()
    if module == 'Mathlib' or module in seen:
        continue
    assert module in statements, module
    body = uncomment(statements[module].read_text())
    assert not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|theorem|lemma)\b', body), module
    seen.add(module)
    pending.extend(imports(body))
assert seen == set(statements)

for p in list((R/'EvenFive').glob('*.lean'))+[R/'palomar/EvenFive/Solution.lean']:
    s=uncomment(p.read_text())
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',s),p
assert (R/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
assert '31ce06eaadf4a200c0e1407c5f10953cf606b8f8' in (R/'lakefile.toml').read_text()
print('Source and dependency checks passed.')
