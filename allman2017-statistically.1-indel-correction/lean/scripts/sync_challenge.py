#!/usr/bin/env python3
"""Regenerate byte-identical definitions and theorem signatures, or check them."""
import json
from pathlib import Path
import re
import sys

LEAN = Path(__file__).resolve().parents[1]
PAL = LEAN / 'palomar/IndelMoments'
targets = json.loads((LEAN / 'scripts/targets.json').read_text())
shared = (LEAN / 'IndelMoments/Defs.lean').read_text().split('import Mathlib\n', 1)[1].strip()
head = 'namespace IndelMomentsChallenge\n\nnoncomputable section\n\nopen IndelMoments\nopen scoped BigOperators\n\n'
challenge = 'import Mathlib\n\n-- BEGIN SHARED DEFINITIONS\n'+shared+'\n-- END SHARED DEFINITIONS\n\n'+head
solution = 'import IndelMoments.Recovery\n\n'+head
for target in targets:
    source = (LEAN / f"IndelMoments/{target['module']}.lean").read_text()
    match = re.search(r'^theorem '+re.escape(target['name'])+r'\b[\s\S]*? := by', source, re.M)
    assert match, target['name']
    prefix = '/-- '+target['paper']+'. -/\n'+match.group(0)
    challenge += prefix+'\n  sorry\n\n'
    solution += prefix+'\n  apply IndelMoments.'+target['name']+' <;> assumption\n\n'
challenge += 'end\n\nend IndelMomentsChallenge\n'
solution += 'end\n\nend IndelMomentsChallenge\n'
for name, text in [('Challenge.lean', challenge), ('Solution.lean', solution)]:
    path = PAL / name
    if '--check' in sys.argv:
        assert path.read_text() == text, path
    else:
        path.write_text(text)
print('Challenge/Solution source synchronization: PASS')
