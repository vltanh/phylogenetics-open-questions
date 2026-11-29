#!/usr/bin/env python3
"""Regenerate/check the standalone Challenge definitions and theorem statements.

Every definition fragment is copied verbatim from the proof library. No project
module is imported by the Challenge. The corresponding Solution uses the same
statement text and proves it from the library.
"""
from pathlib import Path
import argparse

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / 'IntervalRF'
PAL = ROOT / 'palomar' / 'IntervalRF'


def between(file, start, end):
    text = (SRC / file).read_text()
    a = text.index(start)
    b = text.index(end, a)
    return text[a:b].rstrip() + '\n'


def wrap(text, variables):
    return 'namespace IntervalRF\n\nopen Finset\n\n' + variables + '\n\n' + text + '\nend IntervalRF\n'


def theorem_statement(text, name):
    """Take a declaration up to its top-level proof assignment.

    Nested named arguments also use `:=`, and direct term proofs need not start
    with `by`. The selected signatures contain no strings or block comments.
    """
    start = text.index('theorem ' + name)
    depth = 0
    for index in range(start, len(text)):
        char = text[index]
        if char in '([{⦃':
            depth += 1
        elif char in ')]}⦄':
            depth -= 1
        elif depth == 0 and text.startswith(':=', index):
            statement = text[start:index].rstrip()
            assert '\ntheorem ' not in statement, name
            return statement
    raise ValueError(f'Missing proof assignment: {name}')


def content():
    common = 'variable {α G : Type*} [Fintype α] [DecidableEq α]\nvariable [AddCommGroup G] [Fintype G] [DecidableEq G]'
    fragments = [(SRC / 'Defs.lean').read_text().split('namespace IntervalRF\n', 1)[1]]
    definitions = 'namespace IntervalRF\n' + fragments[0]
    definitions += '\n' + wrap(between('Collision.lean', '/-- A shared random leaf weight', '/-- Fixing every coordinate'), common)
    definitions += '\n' + wrap(between('Collision.lean', '/-- Ordered pairs', '/-- The bad-seed definition'), common)
    definitions += '\n' + wrap(between('Prefix.lean', '/-- Prefix sets', '/-- Prefix differences'), common)
    definitions += '\n' + wrap(between('Algorithm.lean', '/-- An encoded cluster', '/-- The bucket lookup'),
        'variable {α G : Type*} [Fintype α] [DecidableEq α]')
    for a, b in [('/-- Exact rectangle-query count', '/-- At most `M'),
                 ('/-- Distinct decoded input clusters', 'theorem checker_eq_true'),
                 ('/-- The seeds rejected', 'theorem rejectedSeeds_eq')]:
        definitions += '\n' + wrap(between('Algorithm.lean' if a.startswith('/-- Exact rectangle') else 'Retry.lean', a, b), common.replace(' [Fintype G]', ''))

    selected = [
        ('Geometry.lean', 'overlap_eq_inter_card', 'p q A B hA hB'),
        ('Geometry.lean', 'equality_certificate_iff', 'p q A B hA hB'),
        ('Geometry.lean', 'rectangle_query_count', 'A B'),
        ('Prefix.lean', 'prefix_fingerprint_eq', 'p w A hA'),
        ('Algorithm.lean', 'checker_accepts_iff', 'rows w'),
        ('Algorithm.lean', 'certifiedTrial_sound', 'A B w d h'),
        ('Collision.lean', 'collision_seed_bound', 'A B hne'),
        ('Collision.lean', 'bad_seed_bound', 'S'),
        ('Collision.lean', 'at_most_half_bad', 'S hq'),
        ('Retry.lean', 'certified_retry_tail', 'rows t hq'),
        ('Algorithm.lean', 'trialQueries_bound', 'rows w s hs'),
    ]
    imports = '''module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

'''
    challenge = imports + '-- BEGIN SHARED DEFINITIONS\n' + definitions + '\n-- END SHARED DEFINITIONS\n\n'
    solution = 'module\n\npublic import IntervalRF.Retry\n\n@[expose] public section\n\n'
    header = 'namespace IntervalRFChallenge\n\nopen IntervalRF Finset\n\n' + common + '\n\n'
    challenge += header
    solution += header
    for file, name, args in selected:
        text = (SRC / file).read_text()
        statement = theorem_statement(text, name)
        # Retry declares this instance explicitly; omit the enclosing section's
        # instance so its exported statement has the same binders as the library.
        prefix = 'omit [Fintype G] in\n' if name == 'certified_retry_tail' else ''
        challenge += prefix + statement + ' := by\n  sorry\n\n'
        solution += prefix + statement + ' := by\n  exact IntervalRF.' + name + ' ' + args + '\n\n'
    challenge += 'end IntervalRFChallenge\n'
    solution += 'end IntervalRFChallenge\n'
    return {'Challenge.lean': challenge, 'Solution.lean': solution}, [x[1] for x in selected]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    files, _ = content()
    for filename, expected in files.items():
        target = PAL / filename
        if args.check:
            assert target.read_text() == expected, f'Stale {target}'
        else:
            target.write_text(expected)
    for filename in ('comparator.json', 'formalization.yaml'):
        canonical = (PAL / filename).read_bytes()
        target = ROOT / filename
        if args.check:
            assert target.read_bytes() == canonical, f'Stale project-level {filename}'
        else:
            target.write_bytes(canonical)
    print('Challenge definitions/statements match source; Solution statements match; metadata/config copies match.')


if __name__ == '__main__':
    main()
