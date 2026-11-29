#!/usr/bin/env python3
"""Check definition copies and the three public Challenge/Solution statements."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def definitions(text):
    return text.split('-- BEGIN SHARED DEFINITIONS\n', 1)[1].split(
        '\n-- END SHARED DEFINITIONS', 1)[0]


def signature(text, name):
    start = text.index('theorem ' + name)
    stop = text.index(':= by', start)
    return ' '.join(text[start:stop].split())


defs = (ROOT / 'HaplotypeCuts/Defs.lean').read_text()
challenge = (ROOT / 'palomar/HaplotypeCuts/Challenge.lean').read_text()
solution = (ROOT / 'palomar/HaplotypeCuts/Solution.lean').read_text()
assert definitions(defs) == definitions(challenge)
assert 'HaplotypeCuts.Challenge' not in solution
names = ['general_lbsha', 'used_resolution_approximation', 'cut_basis_density']
for name in names:
    assert signature(challenge, name) == signature(solution, name), name
assert len(re.findall(r'^\s+sorry\s*$', challenge, flags=re.M)) == len(names)
for path in [*(ROOT / 'HaplotypeCuts').glob('*.lean'),
             ROOT / 'palomar/HaplotypeCuts/Solution.lean']:
    source = path.read_text()
    assert not re.search(r'\b(sorry|sorryAx|native_decide)\b', source), path
    assert not re.search(r'^\s*axiom\b', source, re.M), path
print('Shared definitions match; three statement signatures match; library and Solution have no holes.')
