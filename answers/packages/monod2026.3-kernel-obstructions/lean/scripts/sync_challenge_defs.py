#!/usr/bin/env python3
"""Generate/check independent Palomar files from explicit reviewed source targets.

The Challenge imports only Mathlib and repeats shared definitions verbatim under
TropicalKernels. The separate Solution imports the proof library, has byte-identical
statements, and applies its theorems. This script performs source checks, not Lean
elaboration or Comparator verification. Run from any directory with --check for CI.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TARGETS = json.loads((ROOT / 'scripts/targets.json').read_text())
DEST = ROOT / 'palomar/TropicalKernels'


def definition_block(module):
    text = (ROOT / f'TropicalKernels/{module}.lean').read_text()
    start = text.index('namespace TropicalKernels\n')
    if module == 'Defs':
        return text[start:].strip() + '\n'
    end = text.index('\ntheorem ', start)
    return text[start:end].strip() + '\n\nend\nend TropicalKernels\n'


def statement(target):
    text = (ROOT / f"TropicalKernels/{target['module']}.lean").read_text()
    matches = list(re.finditer(r'^theorem ' + re.escape(target['name']) + r'\b', text, re.M))
    assert len(matches) == 1, target
    start = matches[0].start()
    end = text.index(':=', start)
    return text[start:end].rstrip()


def generated():
    common = 'open scoped BigOperators\n\nnamespace TropicalKernelsChallenge\nopen TropicalKernels\nnoncomputable section\n\n'
    challenge = 'import Mathlib\n\n/-! Independent statements; deliberate Challenge placeholders only. -/\n\n'
    for module in ['Defs', 'Nugget', 'Cube']:
        challenge += f'-- BEGIN SHARED DEFINITIONS {module}\n'
        challenge += definition_block(module)
        challenge += f'-- END SHARED DEFINITIONS {module}\n\n'
    challenge += common
    solution = 'import TropicalKernels\n\n/-! Source-reviewed proofs; uncompiled. Do not import Challenge here. -/\n\n' + common
    for target in TARGETS:
        sig = statement(target)
        challenge += sig + ' := by\n  sorry\n\n'
        args = (' ' + target['args']) if target['args'] else ''
        solution += sig + f" := by\n  exact TropicalKernels.{target['name']}{args}\n\n"
    closing = 'end\nend TropicalKernelsChallenge\n'
    comparator = {
        'challenge_module': 'TropicalKernels.Challenge',
        'solution_module': 'TropicalKernels.Solution',
        'theorem_names': ['TropicalKernelsChallenge.' + t['name'] for t in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    return {
        'Challenge.lean': challenge + closing,
        'Solution.lean': solution + closing,
        'comparator.json': json.dumps(comparator, indent=2, ensure_ascii=False) + '\n',
    }


def main():
    if any(a != '--check' for a in sys.argv[1:]):
        raise SystemExit('Usage: sync_challenge_defs.py [--check]')
    check = '--check' in sys.argv
    for name, content in generated().items():
        path = DEST / name
        if check:
            assert path.read_text() == content, f'{name} differs: rerun this script without --check'
        else:
            path.write_text(content)
    print(f'{len(TARGETS)} target statements and all shared definitions: ' + ('matched' if check else 'generated'))


if __name__ == '__main__':
    main()
