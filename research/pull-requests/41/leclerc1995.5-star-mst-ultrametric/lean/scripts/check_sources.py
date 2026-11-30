#!/usr/bin/env python3
"""Static synchronization check only. This is NOT Lean or kernel verification."""
import json,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
ns='StarMST'
def block(s):
    return s.split('-- BEGIN SHARED DEFINITIONS\n',1)[1].split('-- END SHARED DEFINITIONS',1)[0]
d=(ROOT/ns/'Defs.lean').read_text()
c=(ROOT/'palomar'/ns/'Challenge.lean').read_text()
s=(ROOT/'palomar'/ns/'Solution.lean').read_text()
m=(ROOT/ns/'Main.lean').read_text()
assert re.findall(r'(?m)^import\s+(.+)$',c)==['Mathlib'],'Challenge must import only Mathlib'
assert block(c)==block(d),'Challenge definitions differ'
config=json.loads((ROOT/'palomar'/ns/'comparator.json').read_text())
for fq in config['theorem_names']:
    name=fq.split('.')[-1]
    pattern=r'(?m)^theorem '+re.escape(name)+r'\b[\s\S]*? := by\n'
    ch=re.search(pattern,c);so=re.search(pattern,s);lib=re.search(pattern,m)
    assert ch and so and lib and ch.group()==so.group()==lib.group(),f'Signature mismatch: {name}'
for p in list((ROOT/ns).glob('*.lean'))+[ROOT/'palomar'/ns/'Solution.lean']:
    txt=p.read_text()
    txt=re.sub(r'/-[\s\S]*?-/', '',txt)
    txt=re.sub(r'--[^\n]*','',txt)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',txt),f'Forbidden declaration in {p}'
print(f'Static source check: identical shared definitions and {len(config["theorem_names"])} library/Challenge/Solution signatures; no proof holes in library/Solution.')
print('Lean compilation, kernel verification and Palomar replay: NOT RUN.')
