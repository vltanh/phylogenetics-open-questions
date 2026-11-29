#!/usr/bin/env python3
"""Static source correspondence audit. This does not elaborate or verify Lean."""
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1]
PAL = LEAN / 'palomar/IndelMoments'


def signature(text, name):
    match = re.search(r'^theorem '+re.escape(name)+r'\b[\s\S]*? := by', text, re.M)
    assert match, name
    return match.group(0)


def main():
    targets = json.loads((LEAN / 'scripts/targets.json').read_text())
    definitions = (LEAN / 'IndelMoments/Defs.lean').read_text().split('import Mathlib\n', 1)[1].strip()
    challenge = (PAL / 'Challenge.lean').read_text()
    solution = (PAL / 'Solution.lean').read_text()
    copied = challenge.split('-- BEGIN SHARED DEFINITIONS\n', 1)[1].split('\n-- END SHARED DEFINITIONS', 1)[0].strip()
    assert copied == definitions, 'Challenge definitions differ from library.'
    assert re.findall(r'^import (.+)$', challenge, re.M) == ['Mathlib']
    for target in targets:
        library = (LEAN / f"IndelMoments/{target['module']}.lean").read_text()
        sig = signature(library, target['name'])
        assert signature(challenge, target['name']) == sig
        assert signature(solution, target['name']) == sig
    library_files = sorted((LEAN / 'IndelMoments').glob('*.lean')) + [PAL / 'Solution.lean']
    for path in library_files:
        source = path.read_text()
        # These source tokens are forbidden even inside comments to keep the audit simple.
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', source), path
    assert len(re.findall(r'^  sorry$', challenge, re.M)) == len(targets)
    config = json.loads((PAL / 'comparator.json').read_text())
    assert config['theorem_names'] == ['IndelMomentsChallenge.'+t['name'] for t in targets]
    assert config['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
    result = dict(result='PASS', target_signatures=len(targets), definitions='byte-identical',
                  challenge_imports=['Mathlib'],
                  solution_admissions=0, new_axiom_declarations=0,
                  lean_compiled=False, kernel_checked=False,
                  comparator_run=False, nanoda_run=False)
    print(json.dumps(result, indent=2))
    return result


if __name__ == '__main__':
    main()
