#!/usr/bin/env python3
"""Check or regenerate independent Challenge definitions and exact target signatures.

This is a source-alignment check, not Lean elaboration or a proof-kernel check.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
BEGIN = '-- BEGIN SHARED DEFINITIONS\n'
END = '-- END SHARED DEFINITIONS\n'
TARGETS = [
    ('Main', 'all_tree_gap', 't ht'),
    ('Main', 'exact_optimizer', 't ht'),
    ('Main', 'pareto_counterexample', ''),
    ('Main', 'starred_counterexample', ''),
    ('Main', 'rooted_exact_optimizer', 't ht'),
    ('Weights', 'exact_weight_cone', 'a b c'),
    ('Weights', 'exact_unique_weight_cone', 'a b c'),
    ('Main', 'target_distance_bound', 't ht'),
]


def signature(module, name):
    text = (ROOT/'MSSPareto'/f'{module}.lean').read_text()
    match = re.search(r'^theorem '+re.escape(name)+r'\b[\s\S]*? :=', text, re.M)
    assert match, name
    return match.group()[:-3]


def expected():
    defs = (ROOT/'MSSPareto/Defs.lean').read_text()
    shared = defs[defs.index(BEGIN):defs.index(END)+len(END)]
    challenge = ('import Mathlib\n\n/-! Independent statement environment.\n'
                 'Only the eight declared targets have intentional proof holes. -/\n\n' +
                 shared + '\nnamespace MSSParetoChallenge\nopen MSSPareto\n\n')
    solution = ('import MSSPareto.Weights\n\n'
                'namespace MSSParetoChallenge\nopen MSSPareto\n\n')
    for module, name, args in TARGETS:
        sig = signature(module, name)
        challenge += sig + ' := by\n  sorry\n\n'
        solution += sig + ' := by\n  exact MSSPareto.'+name+(' '+args if args else '')+'\n\n'
    challenge += 'end MSSParetoChallenge\n'
    solution += 'end MSSParetoChallenge\n'
    comparator = {
        'challenge_module': 'MSSPareto.Challenge',
        'solution_module': 'MSSPareto.Solution',
        'theorem_names': ['MSSParetoChallenge.'+name for _, name, _ in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    return {'Challenge.lean': challenge, 'Solution.lean': solution,
            'comparator.json': json.dumps(comparator, indent=2)+'\n'}


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--write', action='store_true')
    args = p.parse_args()
    for name, value in expected().items():
        path = ROOT/'palomar/MSSPareto'/name
        if args.write:
            path.write_text(value)
        else:
            assert path.read_text() == value, f'{name} differs; inspect then use --write'
    forbidden = re.compile(r'\b(sorry|admit|axiom|native_decide)\b')
    checked = 0
    for path in ROOT.rglob('*.lean'):
        if path.name == 'Challenge.lean' or '.lake' in path.parts:
            continue
        text = path.read_text()
        text = re.sub(r'/\-[\s\S]*?\-/', '', text)
        text = re.sub(r'--[^\n]*', '', text)
        assert not forbidden.search(text), f'Unpermitted token in {path}'
        checked += 1
    challenge = (ROOT/'palomar/MSSPareto/Challenge.lean').read_text()
    assert len(re.findall(r'^  sorry$', challenge, re.M)) == len(TARGETS)
    assert re.findall(r'^import (.+)$', challenge, re.M) == ['Mathlib']
    print(json.dumps({'targets': len(TARGETS), 'source_files_checked': checked,
                     'challenge_only_placeholders': len(TARGETS),
                     'definitions_and_signatures_match': True,
                     'lean_compilation_performed': False}, indent=2))


if __name__ == '__main__':
    main()
