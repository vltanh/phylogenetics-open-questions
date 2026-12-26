#!/usr/bin/env python3
"""Check source fidelity and packaging; this does not compile or kernel-check Lean."""
import json
from pathlib import Path
import re
ROOT = Path(__file__).resolve().parents[1]

def shared(text):
    start='-- BEGIN SHARED DEFINITIONS'
    end='-- END SHARED DEFINITIONS'
    return text[text.index(start):text.index(end)+len(end)]

def statements(text):
    return {m.group(1):m.group(0) for m in re.finditer(r'^theorem (\w+)\b[\s\S]*? := by',text,re.M)}

lib=(ROOT/'PTPExtrema/Main.lean').read_text()
defs=(ROOT/'PTPExtrema/Defs.lean').read_text()
challenge=(ROOT/'palomar/PTPExtrema/Challenge.lean').read_text()
solution=(ROOT/'palomar/PTPExtrema/Solution.lean').read_text()
assert shared(defs)==shared(challenge)
assert statements(lib)==statements(challenge)==statements(solution)
for path in (ROOT/'PTPExtrema').glob('*.lean'):
    assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', path.read_text())
assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', solution)
cfg=json.loads((ROOT/'palomar/PTPExtrema/comparator.json').read_text())
assert cfg['theorem_names']==['PTPExtremaChallenge.'+x for x in statements(lib)]
assert len(re.findall(r'\bsorry\b',challenge))==len(statements(lib))
manifest=json.loads((ROOT/'lake-manifest.json').read_text())
assert manifest['name']=='PTPExtrema'
assert next(p for p in manifest['packages'] if p['name']=='mathlib')['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (ROOT/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
print(f'{len(statements(lib))} exact aligned statements; shared definitions match; solution has no proof holes.')
print('Source/package checks only: Lean elaboration, kernel checking, axiom audit and Comparator NOT RUN.')
