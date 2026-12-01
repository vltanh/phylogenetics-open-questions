#!/usr/bin/env python3
"""Static statement comparison and proof-hole audit. This is not kernel checking."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
cfg = json.loads((ROOT/'palomar/CollessObstruction/comparator.json').read_text())
challenge = (ROOT/'palomar/CollessObstruction/Challenge.lean').read_text()
solution = (ROOT/'palomar/CollessObstruction/Solution.lean').read_text()


def signature(source, name):
    start = source.index('theorem '+name+' ')
    end = source.index(':=', start)
    return re.sub(r'\s+', ' ', source[start:end]).strip()


for full in cfg['theorem_names']:
    name = full.split('.')[-1]
    assert signature(challenge, name) == signature(solution, name), name
for path in list((ROOT/'CollessObstruction').glob('*.lean')) + [ROOT/'palomar/CollessObstruction/Solution.lean']:
    # Remove comments before checking source tokens.
    source = re.sub(r'/\-.*?\-/', '', path.read_text(), flags=re.S)
    source = re.sub(r'--[^\n]*', '', source)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', source), path
assert len(re.findall(r'\bsorry\b', challenge)) == len(cfg['theorem_names'])
print(f"{len(cfg['theorem_names'])} exact target signatures; no holes or custom axioms in proof sources.")
