#!/usr/bin/env python3
"""Rebuild or byte-check the independent Palomar interfaces; no Lean execution."""
import argparse
import json
import pathlib
import re

LEAN = pathlib.Path(__file__).resolve().parents[1]
NS = 'MaximumKernel'
TARGETS = {
    'hierarchy_rootOn': 'Trees',
    'cutTrace_eq_iff_trace_rootOn': 'Trees',
    'outgroup_roundtrip': 'Trees',
    'common_anchor': 'Reduction',
    'pad_feasible': 'Reduction',
    'decode_feasible': 'Reduction',
    'budget_equivalence': 'Reduction',
    'optimum_preserved': 'Reduction',
    'optimal_projection_exact': 'Reduction',
    'retained_plus_loss': 'Reduction',
    'universal_root_bound': 'Reduction',
    'common_root_budget': 'Reduction',
}


def signature(text, name):
    match = re.search(r'^theorem\s+' + re.escape(name) + r'\b', text, re.M)
    if match is None:
        raise ValueError(name)
    stop = text.index(':=', match.start())
    return text[match.start():stop].rstrip()


def generated():
    sources = {name: (LEAN / NS / (name + '.lean')).read_text()
               for name in ('Defs', 'Trees', 'Reduction')}
    challenge = sources['Defs'].replace('namespace MaximumKernel', 'namespace MaximumKernelChallenge')
    challenge = challenge.replace('end MaximumKernel', 'end MaximumKernelChallenge')
    challenge += '''\nnamespace MaximumKernelChallenge
open Finset
open scoped BigOperators
variable {α I : Type*} [DecidableEq α] [Fintype I]
\n'''
    for name, module in TARGETS.items():
        challenge += signature(sources[module], name) + ' := by\n  sorry\n\n'
    challenge += 'end MaximumKernelChallenge\n'
    # Structures in the independent Challenge are independent Lean constants.
    # Concatenating the same proof sources in its namespace avoids a false
    # definitional-equality claim between separately declared structures.
    solution = 'import Mathlib\n\n-- Generated from the reviewed proof library.\n'
    for name in ('Defs', 'Trees', 'Reduction'):
        part = re.sub(r'^import .+\n', '', sources[name], flags=re.M)
        part = part.replace('namespace MaximumKernel', 'namespace MaximumKernelChallenge')
        part = part.replace('end MaximumKernel', 'end MaximumKernelChallenge')
        solution += '\n' + part
    comparator = {
        'challenge_module': 'MaximumKernel.Challenge',
        'solution_module': 'MaximumKernel.Solution',
        'theorem_names': ['MaximumKernelChallenge.' + x for x in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    return {'Challenge.lean': challenge, 'Solution.lean': solution,
            'comparator.json': json.dumps(comparator, indent=2) + '\n'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    directory = LEAN / 'palomar' / NS
    directory.mkdir(parents=True, exist_ok=True)
    for name, content in generated().items():
        path = directory / name
        if args.check:
            assert path.read_text() == content, f'Stale interface: {path}'
        else:
            path.write_text(content)
    print(f'{len(TARGETS)} exact targets; canonical definitions and proof snapshots agree.')


if __name__ == '__main__':
    main()
