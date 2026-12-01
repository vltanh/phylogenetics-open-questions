#!/usr/bin/env python3
"""Static source equality and proof-hole checks; not a Lean compiler."""
from pathlib import Path
import json
import re

root=Path(__file__).resolve().parents[1]
challenge=root/'palomar'/'SuccinctGDL'/'Challenge.lean'
solution=root/'palomar'/'SuccinctGDL'/'Solution.lean'

def signatures(path):
    return [(name,' '.join(stmt.split())) for name,stmt in
            re.findall(r'\btheorem\s+(\w+)\s+([\s\S]*?)\s*:=\s*by',path.read_text())]

assert signatures(challenge)==signatures(solution), 'Challenge and Solution signatures differ'
targets=json.loads((challenge.parent/'comparator.json').read_text())['theorem_names']
assert targets==['SuccinctGDLChallenge.'+n for n,_ in signatures(challenge)]
assert re.findall(r'^import\s+(.*)$',challenge.read_text(),re.M)==['SuccinctGDL.Defs']
defs=(root/'SuccinctGDL'/'Defs.lean').read_text()
assert not re.search(r'^\s*(?:theorem|lemma|axiom)\s',defs,re.M)
for path in [*list((root/'SuccinctGDL').glob('*.lean')),solution]:
    # None of these files currently uses nested comments; stripping is enough
    # for this source check. Lean compilation remains the authoritative gate.
    source=re.sub(r'/\*[\s\S]*?\*/','',path.read_text())
    source=re.sub(r'--[^\n]*','',source)
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',source),path
print(f'{len(targets)} exact Challenge/Solution signatures; theorem-free definition boundary; no proof holes')
