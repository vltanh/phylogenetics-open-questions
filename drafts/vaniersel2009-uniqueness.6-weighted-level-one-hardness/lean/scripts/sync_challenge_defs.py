#!/usr/bin/env python3
"""Verify/rewrite two verbatim definition blocks and check exact target signatures.

This is textual checking, not Lean compilation, Comparator, or kernel verification.
"""
from pathlib import Path
import json
import re
import sys
ROOT = Path(__file__).resolve().parent.parent
CHALLENGE = ROOT/'palomar/TripletHardness/Challenge.lean'
SOLUTION = ROOT/'palomar/TripletHardness/Solution.lean'
PAIRS = [('Defs','SHARED'),('UnweightedDefs','UNWEIGHTED')]

def block(text,tag):
    begin = '-- BEGIN '+tag+' DEFINITIONS\n'
    end = '-- END '+tag+' DEFINITIONS\n'
    assert text.count(begin) == text.count(end) == 1
    start,stop = text.index(begin),text.index(end)+len(end)
    return start,stop,text[start:stop]

def signature(text,name):
    match = re.search(r'(?m)^(?:theorem|lemma) '+re.escape(name)+r'\b',text)
    assert match,name
    rest=text[match.start():]
    return ' '.join(rest[:rest.index(':= by')].split())

def main():
    assert all(arg=='--check' for arg in sys.argv[1:])
    challenge=CHALLENGE.read_text()
    for module,tag in PAIRS:
        _,_,source=block((ROOT/f'TripletHardness/{module}.lean').read_text(),tag)
        start,stop,current=block(challenge,tag)
        if '--check' in sys.argv:
            assert source==current,module+' definitions drifted'
        else:
            challenge=challenge[:start]+source+challenge[stop:]
    if '--check' not in sys.argv:CHALLENGE.write_text(challenge)
    solution=SOLUTION.read_text()
    records=json.loads((ROOT/'scripts/targets.json').read_text())
    cfg=json.loads((ROOT/'palomar/TripletHardness/comparator.json').read_text())
    assert cfg['theorem_names']==['TripletHardnessChallenge.'+r['name'] for r in records]
    for record in records:
        name=record['name']
        source=(ROOT/f"TripletHardness/{record['module']}.lean").read_text()
        assert signature(challenge,name)==signature(solution,name)==signature(source,name),name
    assert not re.search(r'(?m)^import TripletHardness\.',challenge)
    for path in list((ROOT/'TripletHardness').glob('*.lean'))+[SOLUTION]:
        text=re.sub(r'/\-.*?\-/','',path.read_text(),flags=re.S)
        text=re.sub(r'--[^\n]*','',text)
        assert not re.search(r'\b(sorry|admit|axiom)\b',text),str(path)
    print(f'PASS: two verbatim definition blocks, {len(records)} exact target signatures, '
          'no library/Solution proof placeholders or introduced axioms. Lean was not run.')

if __name__=='__main__':main()
