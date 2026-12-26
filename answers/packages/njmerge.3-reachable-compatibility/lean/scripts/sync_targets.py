#!/usr/bin/env python3
"""Copy literal definitions/signatures into independent Palomar modules."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
GROUPS = [
    ('Matrix', 'variable {α β : Type*}\n', [
        ('qScore_pendant', 'D a hij'),
        ('reduce_pendant', 'D a'),
    ]),
    ('Force', 'variable {α : Type*} [Fintype α]\n', [
        ('forces_expand', 'E B hk hB hE hb'),
    ]),
    ('Schedule', '', [
        ('strict_metric_realization', 's hn'),
    ]),
    ('Occurrences', 'variable {α : Type*}\n', [
        ('disjoint_initial_occurrences', 'taxon'),
        ('label_transition', 'taxon p i'),
        ('first_step_unchanged', 'taxon p hp'),
        ('nonfirst_step_labels', 'taxon p hp'),
        ('no_row_contains_both', 'taxon s p i hi'),
        ('current_pair_tree', 'taxon s i j hi hj hs'),
        ('terminal_compatibility_iff', 'taxon'),
    ]),
    ('Main', 'variable {α β ι : Type*} [DecidableEq α] [DecidableEq β]\n', [
        ('compatible_preimage', 'Q f h'),
    ]),
    ('Main', 'variable {α : Type*} [DecidableEq α]\n', [
        ('initial_compatible', 'taxon hm'),
        ('compatible_prefix', 'taxon s h'),
        ('first_bad_update', 'taxon hm'),
    ]),
    ('Main', 'variable {α ι : Type*} [DecidableEq α]\n', [
        ('feasible_singleton', 'Q h x'),
        ('feasible_split', 'Q S hs'),
        ('private_reduction', 'Q S q hgood hq hrest'),
        ('exact_progress', 'Q S hg hm hn hf'),
        ('exact_lift', 'Q S x y hx hne hm ha'),
    ]),
    ('Main', 'variable {α ι : Type*} [DecidableEq α]\n', [
        ('compatible_feasible', 'Q'),
    ]),
    ('Main', 'variable {α : Type*} [DecidableEq α]\n', [
        ('collapsed_side', 't q h hm h2 h3'),
        ('collapsed_conflict', 't q h'),
    ]),
    ('Pairs', 'variable {α : Type*} [DecidableEq α]\n', [
        ('pairwise_tree_iff', 'q r hq hr'),
        ('obstruction_incompatible', ''),
    ]),
    ('Update', 'variable {α ι : Type*} [DecidableEq α]\n', [
        ('allowed_iff_surviving', 'Q S x y hx hne hm'),
    ]),
    ('Cherry', 'variable {α ι : Type*} [DecidableEq α]\n', [
        ('graft_witness', 'Q S x y hx hy hne hm apart t ht he hd'),
        ('allowed_iff_siblings', 'Q S x y hx hy hne hg hm'),
    ]),
    ('Run', 'variable {α ι : Type*} [DecidableEq α]\n', [
        ('active_compatibility_iff', 'Q S ne hm'),
        ('maximal_run_exists', 'Q S ne'),
        ('exact_run_iff', 'Q S hg hm joins z run'),
    ]),
    ('Mate', 'variable {α ι : Type*} [DecidableEq α]\n', [
        ('fixed_mate_allowed', 'Q S x y hx hne hg hm mate'),
        ('fixed_mate_reduction', 'Q S x y hx hne hg hm mate'),
    ]),
]


def generate():
    source = (ROOT/'ReachableNJ/Defs.lean').read_text()
    definitions = source.split('-- BEGIN SHARED DEFINITIONS\n', 1)[1].split(
        '-- END SHARED DEFINITIONS', 1)[0].rstrip()+'\n'
    challenge = 'module\n\npublic import Mathlib\n\n@[expose] public section\n\n'+definitions+'\nnamespace ReachableNJChallenge\nopen ReachableNJ\n'
    solution = ('module\n\npublic import ReachableNJ.Pairs\npublic import ReachableNJ.Run\n'
                'public import ReachableNJ.Mate\n\npublic section\n\n'
                'namespace ReachableNJChallenge\nopen ReachableNJ\n')
    names = []
    for module, variables, targets in GROUPS:
        text = (ROOT/f'ReachableNJ/{module}.lean').read_text()
        heading = f'\nsection {module}Targets\n'+variables+'\n'
        challenge += heading
        solution += heading
        for name, args in targets:
            match = re.search(r'^theorem '+re.escape(name)+r'\b[\s\S]*? := by\n', text, re.M)
            if match is None:
                raise ValueError(f'missing declaration {module}.{name}')
            signature = match.group(0).removesuffix(' := by\n')
            challenge += signature+' := by\n  sorry\n\n'
            solution += signature+f' := by\n  exact ReachableNJ.{name} {args}'.rstrip()+'\n\n'
            names.append('ReachableNJChallenge.'+name)
        challenge += f'end {module}Targets\n'
        solution += f'end {module}Targets\n'
    challenge += '\nend ReachableNJChallenge\n'
    solution += '\nend ReachableNJChallenge\n'
    config = {'challenge_module': 'ReachableNJ.Challenge', 'solution_module': 'ReachableNJ.Solution',
              'theorem_names': names, 'definition_names': [],
              'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'], 'enable_nanoda': True}
    return {'Challenge.lean': challenge, 'Solution.lean': solution,
            'comparator.json': json.dumps(config, indent=2)+'\n'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for name, text in generate().items():
        path = ROOT/'palomar/ReachableNJ'/name
        if args.check:
            assert path.read_text() == text, f'Out of sync: {path}'
        else:
            path.write_text(text)
    print('PASS: synchronized signatures and definitions')


if __name__ == '__main__':
    main()
