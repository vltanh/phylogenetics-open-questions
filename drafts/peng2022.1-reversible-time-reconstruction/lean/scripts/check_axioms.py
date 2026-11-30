#!/usr/bin/env python3
"""Enforce the permitted axiom set after an actual Lean audit run."""
import json
from pathlib import Path
import re
import sys

root=Path(__file__).resolve().parents[1]
targets=json.loads((root/'palomar/ReversibleTimes/comparator.json').read_text())['theorem_names']
expected=set(targets)|{n.replace('ReversibleTimesChallenge.','ReversibleTimes.') for n in targets}
text=Path(sys.argv[1]).read_text()
assert not re.search(r'\berror\b|sorryAx',text), 'Lean audit errors or admitted proof detected'
seen=set()
for name,raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",text):
    seen.add(name)
    axioms={s.strip() for s in raw.split(',') if s.strip()}
    assert axioms <= {'propext','Classical.choice','Quot.sound'},(name,axioms)
for name in re.findall(r"'([^']+)' does not depend on any axioms",text):seen.add(name)
assert expected <= seen, f'Missing declarations: {sorted(expected-seen)}'
print(f'{len(expected)} library and independent solution declarations passed the axiom allowlist.')
