#!/usr/bin/env python3
"""Generate or check independent definitions and exact target signatures."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('PartitionIE/Core.lean', 'PartitionIE', 'degree_rigidity', 'N q w p hq hc'),
    ('PartitionIE/Core.lean', 'PartitionIE', 'signedPolynomial_eq_covers', 'N F w'),
    ('PartitionIE/Core.lean', 'PartitionIE', 'coefficient_eq_count', 'N q F w hq'),
    ('PartitionIE/Core.lean', 'PartitionIE', 'coefficient_pos_iff', 'N q F w hq'),
    ('PartitionIE/Core.lean', 'PartitionIE', 'algebraicCosts_eq_feasibleCosts', 'N F w'),
    ('PartitionIE/Core.lean', 'PartitionIE', 'witness_split_iff', 'F w q j x'),
    ('TripletMin/Main.lean', 'TripletMin', 'component_count_le', 'S blocks h'),
    ('TripletMin/Main.lean', 'TripletMin', 'totalCost_eq_joinScore', 'S blocks opt p'),
    ('TripletMin/Main.lean', 'TripletMin', 'empty_child_cost', 'S blocks opt hzero'),
    ('TripletMin/Main.lean', 'TripletMin', 'local_coefficient_iff', 'cap q S blocks opt hq'),
    ('TripletMin/Main.lean', 'TripletMin', 'stepCosts_eq_algebraicCosts', 'cap S blocks opt'),
    ('TripletMin/Main.lean', 'TripletMin', 'unordered_partition_padding', 'Q hQ'),
    ('TripletMin/Main.lean', 'TripletMin', 'planBlocks_partition', 'p hp'),
    ('TripletMin/Main.lean', 'TripletMin', 'proper_partition_card_ge_two', 'S blocks hcover hc Q hQ hproper'),
    ('TripletMin/Main.lean', 'TripletMin', 'joinScore_eq_sum_planBlocks', 'S blocks opt hzero p hp'),
    ('TripletMin/Main.lean', 'TripletMin', 'local_plan_iff_unordered_partition', 'S blocks opt hblocks hc hzero q'),
    ('TripletMin/Main.lean', 'TripletMin', 'local_coefficient_iff_unordered_partition', 'cap q S blocks opt hblocks hc hzero hq'),
    ('TripletMin/Main.lean', 'TripletMin', 'subset_weight_sum', 'U'),
    ('TripletMin/Main.lean', 'TripletMin', 'finite_work_bound', 'U c hc'),
    ('TripletMin/Main.lean', 'TripletMin', 'charged_work_bound', 'U c charge factor hf hc hcharge'),
    ('TripletMin/Main.lean', 'TripletMin', 'additional_order_iff', 'required a b ha hb'),
    ('TripletMin/Main.lean', 'TripletMin', 'additional_equality_iff', 'required a b ha hb'),
]


def signature(file, name):
    text = (ROOT / file).read_text()
    match = re.search(r'^theorem ' + re.escape(name) + r'\b', text, re.M)
    if not match:
        raise RuntimeError(f'Missing theorem {name}')
    body = re.search(r' := by\s*\n', text[match.start():])
    if not body:
        raise RuntimeError(f'Missing proof body {name}')
    end = match.start() + body.start()
    return text[match.start():end].rstrip()


def definitions():
    chunks = []
    for file in ['PartitionIE/Defs.lean', 'TripletMin/Defs.lean']:
        chunks.append('\n'.join(line for line in (ROOT / file).read_text().splitlines()
                                if not line.startswith('import ')))
    return '\n\n'.join(chunks)


def generated():
    context = '\nopen scoped BigOperators\nopen PartitionIE TripletMin\n\nnamespace TripletMinChallenge\nnoncomputable section\nattribute [local instance] Classical.propDecidable\nvariable {c r : ℕ}\n\n'
    challenge = 'import Mathlib\n\n' + definitions() + '\n' + context
    solution = 'import TripletMin.Main\n' + context
    for file, namespace, name, args in TARGETS:
        stmt = signature(file, name)
        challenge += stmt + ' := by\n  sorry\n\n'
        solution += stmt + f' := by\n  exact {namespace}.{name} {args}\n\n'
    ending = 'end\nend TripletMinChallenge\n'
    return {'Challenge.lean': challenge + ending, 'Solution.lean': solution + ending,
            'comparator.json': json.dumps({
                'challenge_module': 'TripletMin.Challenge',
                'solution_module': 'TripletMin.Solution',
                'theorem_names': ['TripletMinChallenge.' + t[2] for t in TARGETS],
                'definition_names': [],
                'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
                'enable_nanoda': True}, indent=2) + '\n'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for name, data in generated().items():
        path = ROOT / 'palomar/TripletMin' / name
        if args.check:
            assert path.read_text() == data, f'Stale independent package: {path}'
        else:
            path.write_text(data)
    print(f'{len(TARGETS)} exact target signatures and both definition modules synchronized.')
