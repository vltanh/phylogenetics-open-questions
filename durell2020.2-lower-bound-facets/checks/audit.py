#!/usr/bin/env python3
"""Source alignment/placeholder audit; explicitly not a Lean compiler."""
from pathlib import Path
import json,re
R=Path(__file__).parents[1]
P=R/'lean/palomar/LowerFacets'
C=(P/'Challenge.lean').read_text()
S=(P/'Solution.lean').read_text()
J=json.loads((P/'comparator.json').read_text())
def declarations(text):
    return {m.group(1):re.sub(r'\s+',' ',m.group(2)).strip()
            for m in re.finditer(r'\btheorem\s+(\w+)\s+([\s\S]*?)\s*:=\s*by',text)}
cs,ss=declarations(C),declarations(S)
assert cs==ss
assert set(cs)=={x.split('.')[-1] for x in J['theorem_names']}
assert len(re.findall(r'\bsorry\b',C))==6
assert re.findall(r'public import ([^\n]+)',C)==['Mathlib']
for p in (R/'lean/LowerFacets').glob('*.lean'):
    code=re.sub(r'/\-[\s\S]*?\-/','',p.read_text())
    code=re.sub(r'--[^\n]*','',code)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',code),p
assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',S)
defs=(R/'lean/LowerFacets/Defs.lean').read_text().split('namespace LowerFacets\n',1)[1].rsplit('end LowerFacets',1)[0]
assert defs in C
coords=(R/'lean/LowerFacets/Coordinates.lean').read_text()
coorddefs='/-- Usual dot product'+coords.split('/-- Usual dot product',1)[1].split('theorem expand_symmetric',1)[0]
assert coorddefs in C
manifest=json.loads((R/'lean/lake-manifest.json').read_text())
assert manifest['name']=='LowerFacets'
assert next(p for p in manifest['packages'] if p['name']=='mathlib')['inputRev']=='v4.37.0-rc1'
print(json.dumps({'aligned_targets':len(cs),'independent_challenge':True,
 'definition_blocks_identical':True,'solution_placeholders':0,
 'challenge_placeholders':6,'lean_compilation':'not run'},indent=2))
