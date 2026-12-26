#!/usr/bin/env python3
"""Static fidelity audit only; does not elaborate Lean or execute Comparator."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT/'lean'
PALOMAR = LEAN/'palomar/CertifiedIntegration'
challenge = (PALOMAR/'Challenge.lean').read_text()
solution = (PALOMAR/'Solution.lean').read_text()
config = json.loads((PALOMAR/'comparator.json').read_text())
names = [name.rsplit('.', 1)[1] for name in config['theorem_names']]


def signature(text, name):
    start = text.index('theorem '+name+' ')
    end = text.index(' := by', start)
    return text[start:end]


for name in names:
    expected = signature(challenge, name)
    assert expected == signature(solution, name), name
    matches = []
    for file in (LEAN/'CertifiedIntegration').glob('*.lean'):
        text = file.read_text()
        if 'theorem '+name+' ' in text:
            matches.append(signature(text, name))
    assert matches == [expected], name

for file in list((LEAN/'CertifiedIntegration').glob('*.lean')) + [PALOMAR/'Solution.lean']:
    assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', file.read_text()), file
assert challenge.count('  sorry') == len(names)
assert 'import CertifiedIntegration' not in challenge
prefix = lambda text: text.split('theorem '+names[0]+' ')[0].strip()
assert prefix(challenge) == prefix(solution.replace('import CertifiedIntegration.Ranks', 'import Mathlib'))
print(json.dumps({'targets': len(names), 'literal_statement_alignment': True,
                  'independent_challenge_definitions': True, 'library_solution_holes': 0,
                  'lean_compiled': False, 'comparator_run': False}, indent=2))
