#!/usr/bin/env python3
"""Check standalone definitions and every submission theorem header, without Lean."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
pal = root / 'palomar/MultisampleAnomaly'
challenge = (pal / 'Challenge.lean').read_text()
solution = (pal / 'Solution.lean').read_text()
shared = '\n'.join((root / f'MultisampleAnomaly/{m}.lean').read_text().split('\n', 1)[1]
                   for m in ['PolynomialDefs', 'Defs'])
assert challenge.split('-- BEGIN SHARED DEFINITIONS\n')[1].split('-- END SHARED DEFINITIONS\n')[0] == shared
assert re.findall(r'^import (.+)$', challenge, re.M) == ['Mathlib']

def headers(text):
    return {m[1]: m[0].removesuffix(' := by\n') for m in
            re.finditer(r'^theorem (\w+)([\s\S]*?) := by\n', text, re.M)}

ch, so = headers(challenge), headers(solution)
library = headers('\n'.join((root / f'MultisampleAnomaly/{m}.lean').read_text()
                            for m in ['Main', 'Counts']))
targets = json.loads((pal / 'comparator.json').read_text())['theorem_names']
assert set(ch) == set(so) == {x.split('.')[-1] for x in targets}
for name in ch:
    assert ch[name] == so[name] == library[name], name
for f in [*sorted((root / 'MultisampleAnomaly').glob('*.lean')), pal / 'Solution.lean']:
    # Strip comments before scanning proof-admission commands.
    s = re.sub(r'/\-[\s\S]*?\-/', '', f.read_text())
    s = re.sub(r'--[^\n]*', '', s)
    assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b', s), f
print(f'PASS: shared definitions, {len(ch)} theorem interfaces, and proof-admission scan; Lean not compiled')
