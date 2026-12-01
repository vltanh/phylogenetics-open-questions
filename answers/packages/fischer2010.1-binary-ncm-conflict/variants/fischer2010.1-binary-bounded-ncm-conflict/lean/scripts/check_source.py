#!/usr/bin/env python3
"""Static correspondence checks. This does not elaborate or compile Lean."""
import json,re,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
PAL=ROOT/'palomar/BinaryNCM'

def statement(text,name):
    m=re.search(r'(?m)^theorem '+re.escape(name)+r'\b[\s\S]*? := by',text)
    assert m,name
    return ' '.join(m.group()[:-len(' := by')].split())

challenge=(PAL/'Challenge.lean').read_text()
assert re.findall(r'(?m)^(?:public )?import\s+(.+)$',challenge)==['Mathlib'], 'Challenge must import only Mathlib'
solution=(PAL/'Solution.lean').read_text()
targets=json.loads((PAL/'targets.json').read_text())
for target in targets:
    name=target['name'];source=(ROOT/('BinaryNCM/'+target['module']+'.lean')).read_text()
    assert statement(source,name)==statement(challenge,name)==statement(solution,name),name
    assert 'BinaryNCM.'+name in solution
for f in list((ROOT/'BinaryNCM').glob('*.lean'))+[PAL/'Solution.lean']:
    text=f.read_text()
    assert not re.search(r'(?m)\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s',text),f
assert len(re.findall(r'(?m)^  sorry$',challenge))==len(targets)
print(f'{len(targets)} exact source/Challenge/Solution statements; no source proof holes in the implementation.')
