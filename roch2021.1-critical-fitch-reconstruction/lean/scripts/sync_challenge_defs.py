#!/usr/bin/env python3
"""Regenerate independent definitions and aligned target interfaces from the reviewed draft."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
main = (root / 'CriticalFitch/Main.lean').read_text()
core = (root / 'CriticalFitch/Defs.lean').read_text()
block = core[core.index('-- BEGIN SHARED DEFINITIONS'):
             core.index('-- END SHARED DEFINITIONS') + len('-- END SHARED DEFINITIONS')]
statements = list(re.finditer(r'^theorem (\w+)([\s\S]*?) := by', main, re.M))
pal = root / 'palomar/CriticalFitch'
challenge = ('import Mathlib\n\n/-! Independent specification: deliberate holes only in the named targets. -/\n\n'
             + block + '\n\nnamespace CriticalFitchChallenge\n\nopen CriticalFitch\nopen scoped BigOperators\n\n')
for m in statements:
    challenge += 'theorem ' + m[1] + m[2] + ' := by\n  sorry\n\n'
challenge += 'end CriticalFitchChallenge\n'
(pal / 'Challenge.lean').write_text(challenge)
solution = re.sub(r'^import [^\n]+', 'import CriticalFitch.Main', main, count=1)
solution = solution.replace('namespace CriticalFitch\n',
                            'namespace CriticalFitchChallenge\n\nopen CriticalFitch\n', 1)
solution = solution.replace('end CriticalFitch\n', 'end CriticalFitchChallenge\n')
(pal / 'Solution.lean').write_text(solution)
config = dict(challenge_module='CriticalFitch.Challenge', solution_module='CriticalFitch.Solution',
              theorem_names=['CriticalFitchChallenge.' + m[1] for m in statements], definition_names=[],
              permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'], enable_nanoda=True)
(pal / 'comparator.json').write_text(json.dumps(config, indent=2) + '\n')
(root / 'scripts/Audit.lean').write_text('import CriticalFitch.Main\n\n'
    '-- Run after elaboration, before claiming kernel verification.\n'
    + ''.join('#print axioms CriticalFitch.' + m[1] + '\n' for m in statements))
print(f'Synchronized {len(statements)} target signatures and independent definitions.')
