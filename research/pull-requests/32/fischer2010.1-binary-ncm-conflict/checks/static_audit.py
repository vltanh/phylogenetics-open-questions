#!/usr/bin/env python3
"""Source checks only: does not elaborate Lean or validate a proof term."""
from pathlib import Path
import json
import re

ROOT=Path(__file__).resolve().parents[1]
LEAN=ROOT/'lean'
CHALLENGE=LEAN/'palomar/BinaryNCM/Challenge.lean'
SOLUTION=LEAN/'palomar/BinaryNCM/Solution.lean'


def remove_comments(s):
    # Nested comments are not used in these sources.
    s=re.sub(r'/\-[\s\S]*?\-/', '', s)
    return re.sub(r'--[^\n]*','',s)


def headers(path):
    s=remove_comments(path.read_text())
    return {name: ' '.join(statement.split()) for name,statement in
            re.findall(r'theorem\s+(\w+)\b([\s\S]*?)\s*:=\s*by',s)}


def main():
    c,s=headers(CHALLENGE),headers(SOLUTION)
    assert c==s, 'Challenge/Solution statements differ'
    core={}
    for module in ('Main','Bounds'):
        core.update(headers(LEAN/f'BinaryNCM/{module}.lean'))
    for name, statement in c.items():
        assert core[name]==statement, ('Library statement differs',name)
    for path in LEAN.rglob('*.lean'):
        if path==CHALLENGE:
            continue
        text=remove_comments(path.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|ofReduceBool)\b',text),path
    names=json.loads((LEAN/'palomar/BinaryNCM/comparator.json').read_text())['theorem_names']
    assert set(names)=={'BinaryNCMChallenge.'+name for name in c}
    assert len(c)==8
    print('PASS: 8 matching Challenge/Solution statements; no proof holes or custom axioms outside Challenge')
    print('Lean compilation, kernel axiom audit and Comparator were NOT run.')

if __name__=='__main__':
    main()
