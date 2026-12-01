#!/usr/bin/env python3
"""Generate/check independent Palomar definitions, statements and proof source."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ['Defs', 'Hierarchy', 'Main', 'Outgroup']
TARGETS = [
    'restriction_tree', 'restriction_display', 'caterpillar_tree',
    'score_le_mass', 'compatible_restriction_score',
    'compatible_budget_threshold', 'compatible_optimizer',
    'hypergraph_realization', 'oriented_support', 'orientation_mass',
    'outgroup_tree', 'outgroup_compatible', 'outgroup_mass',
    'absent_outgroup_zero', 'lift_unlift', 'unlift_card',
    'outgroup_positive_threshold',
]


def body(module):
    text = (ROOT / 'LeafBudget' / (module + '.lean')).read_text()
    return text.split('namespace LeafBudget', 1)[1].rsplit('end LeafBudget', 1)[0].strip()


def outputs():
    bodies = {m: body(m) for m in MODULES}
    source = '\n\n'.join(bodies.values())
    headers = []
    for name in TARGETS:
        match = re.search(r'^theorem ' + re.escape(name) + r'\b[\s\S]*? := by', source, re.M)
        if not match:
            raise ValueError('missing theorem header: ' + name)
        headers.append(match.group(0) + '\n  sorry')
    prefix = 'import Mathlib\n\nnamespace LeafBudgetChallenge\n\n'
    suffix = '\n\nend LeafBudgetChallenge\n'
    solution = prefix + source + suffix
    challenge = prefix + bodies['Defs'] + '\n\n' + '\n\n'.join(headers) + suffix
    config = {
        'challenge_module': 'LeafBudget.Challenge',
        'solution_module': 'LeafBudget.Solution',
        'theorem_names': ['LeafBudgetChallenge.' + n for n in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    return {
        ROOT / 'palomar/LeafBudget/Challenge.lean': challenge,
        ROOT / 'palomar/LeafBudget/Solution.lean': solution,
        ROOT / 'palomar/LeafBudget/comparator.json': json.dumps(config, indent=2) + '\n',
        ROOT / 'scripts/Audit.lean': 'import LeafBudget.Outgroup\n\n' +
            '\n'.join('#print axioms LeafBudget.' + n for n in TARGETS) + '\n',
    }


def check_admissions():
    paths = list((ROOT / 'LeafBudget').glob('*.lean')) + [ROOT / 'palomar/LeafBudget/Solution.lean']
    for path in paths:
        source = path.read_text()
        # Source files contain no nested comments; this is a lexical check,
        # not Lean elaboration or dependency inspection.
        source = re.sub(r'/\-[\s\S]*?\-/', '', source)
        source = re.sub(r'--[^\n]*', '', source)
        assert not re.search(r'\b(sorry|admit|axiom|sorryAx)\b', source), path
        assert not re.search(r'\b(native_decide|unsafe)\b', source), path


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for path, expected in outputs().items():
        if args.check:
            assert path.read_text() == expected, 'source drift: ' + str(path)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    check_admissions()
    print(f'{len(TARGETS)} synchronized targets; source admission check passed; Lean not compiled')
