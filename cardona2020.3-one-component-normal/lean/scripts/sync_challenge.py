#!/usr/bin/env python3
"""Keep Palomar definitions and theorem statements identical to the proof library."""
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'palomar' / 'OneComponentNormal'
THEOREMS = [
    ('Ancestry', 'normal_iff_no_comparable_equal_marks'),
    ('Basic', 'canonical_iso_iff_eq'),
    ('Normalization', 'unique_canonical_representative'),
    ('Basic', 'mem_objects_iff'),
    ('Extremal', 'exists_chain_of_one_leaf'),
    ('Extremal', 'two_leaves_le_of_reticulation'),
    ('Extremal', 'matches_two_leaves_unique'),
    ('Extremal', 'count_two_leaves'),
    ('Extremal', 'extremal_count_formula'),
    ('Recurrence', 'profileCount_recurrence'),
    ('Recurrence', 'countDP_eq_profileCount'),
    ('Recurrence', 'exactCount_eq_count'),
    ('Recurrence', 'networkCountDP_correct'),
    ('Relabel', 'count_eq_scalarCount'),
    ('Relabel', 'networkCount_eq_choose_mul'),
    ('Scalar', 'scalarCount_recurrence'),
    ('ScalarDP', 'scalarDP_eq_scalarCount'),
    ('ScalarDP', 'scalarNetworkCount_correct'),
]
CALLS = {
    'normal_iff_no_comparable_equal_marks': 't',
    'canonical_iso_iff_eq': 'ht hu',
    'unique_canonical_representative': 'h',
    'mem_objects_iff': 'U S D t',
    'exists_chain_of_one_leaf': 'h',
    'two_leaves_le_of_reticulation': 'hD h',
    'matches_two_leaves_unique': 'a b hab D t',
    'count_two_leaves': 'U D hU',
    'extremal_count_formula': 'X',
    'profileCount_recurrence': 'U M',
    'countDP_eq_profileCount': 'n U M h',
    'exactCount_eq_count': 'U D',
    'networkCountDP_correct': 'X k',
    'count_eq_scalarCount': 'U S D hSD',
    'networkCount_eq_choose_mul': 'X k',
    'scalarCount_recurrence': 'o s d',
    'scalarDP_eq_scalarCount': 'fuel o s d hfuel',
    'scalarNetworkCount_correct': 'n k',
}

def source(module):
    return (ROOT / 'OneComponentNormal' / f'{module}.lean').read_text()

def between(text, start, stop):
    return text[text.index(start):text.index(stop, text.index(start))].rstrip()

def render():
    defs = source('Defs')
    # The challenge owns its own copy of the complete independent core specification.
    extra = '\nnamespace OneComponentNormal.Core\n\nopen scoped BigOperators\n\n'
    extra += between(source('Extremal'), 'def chain :', '@[simp] theorem leaves_chain') + '\n\n'
    extra += between(source('Ancestry'), 'inductive Above :', '/-- The local normality') + '\n\n'
    extra += between(source('Extremal'), 'def extremalCount ', '/-- Different ordinary-leaf sets')
    extra += '\n\n' + between(source('Recurrence'), 'def Profile ', '@[simp] theorem mem_singleMarks')
    extra += '\n\n' + between(source('Relabel'), 'def scalarCount ', '/-- Cardinality compression')
    extra += '\n\n' + between(source('Scalar'), 'def scalarStep ', '@[simp] theorem scalarCount_zero')
    extra += '\n\n' + between(source('ScalarDP'), 'def scalarDP :', '/-- The recurrence and')
    extra += '\n\n' + between(source('ScalarDP'), 'def scalarNetworkCount ', '/-- Exact all-parameter')
    extra += '\n\nend OneComponentNormal.Core\n'
    challenge = defs.replace('module\n', 'module\n\npublic import Mathlib.Data.Finset.Powerset\npublic import Mathlib.Data.Multiset.Powerset\npublic import Mathlib.Order.Interval.Finset.Nat\n', 1) + extra
    challenge += '\n/-! Statement-only Palomar challenge. Intentional proof placeholders below. -/\n'
    challenge += '\nnamespace OneComponentNormalChallenge\n\nopen OneComponentNormal OneComponentNormal.Core\n\nopen scoped BigOperators\n\n'
    solution = 'module\n\npublic import OneComponentNormal.Main\n\n@[expose] public section\n\nnamespace OneComponentNormalChallenge\n\nopen OneComponentNormal OneComponentNormal.Core\n\nopen scoped BigOperators\n\n'
    for module, name in THEOREMS:
        match = re.search(r'\btheorem ' + name + r'\b.*?\s:=', source(module), re.S)
        if not match:
            raise ValueError(f'Cannot find {module}.{name}')
        statement = match.group(0) + ' by'
        challenge += statement + '\n  sorry\n\n'
        solution += statement + '\n  exact OneComponentNormal.Core.' + name + ' ' + CALLS[name] + '\n\n'
    challenge += 'end OneComponentNormalChallenge\n'
    solution += 'end OneComponentNormalChallenge\n'
    return {'Challenge.lean': challenge, 'Solution.lean': solution}

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for name, text in render().items():
        target = DEST / name
        if args.check:
            if not target.exists() or target.read_text() != text:
                raise SystemExit(f'Out of sync: {target}')
        else:
            target.write_text(text)
    print('Palomar definitions and statements synchronized' + (' (checked)' if args.check else ''))
