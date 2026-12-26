#!/usr/bin/env python3
"""Regenerate identical Challenge/Solution declarations from the proof sources."""
from pathlib import Path
import json
import re

BASE = Path(__file__).resolve().parents[1]
LEAN = BASE / 'lean'
PALOMAR = LEAN / 'palomar/PPMSubset'

DAG = [
    ('Main', 'parent_count_eq_families', 'a'),
    ('Main', 'partition_iff_cover_rank', 'C'),
    ('Main', 'ranked_product_expansion', 'a S'),
    ('Main', 'parent_count_mobius', 'a'),
    ('Main', 'ranked_rooted', 'p h'),
    ('Main', 'ppm_feasible_rooted', 'f p h'),
    ('Main', 'abundance_nonnegative_iff', 'f p v'),
    ('Main', 'completion_partition', 'P g'),
    ('Main', 'prefix_count_zero', 'P p'),
    ('Main', 'prefix_count_full', 'P p hp'),
    ('Main', 'prefix_count_positive', 'P p hp k'),
    ('Main', 'prefix_count_step', 'P p k'),
    ('Main', 'prefix_count_next', 'P p k'),
    ('Main', 'self_reduction_uniform', 'P p hp'),
    ('Main', 'ppm_self_reduction_uniform', 'f p hp'),
    ('Main', 'edge_marginal', 'P E h'),
    ('Separation', 'separation_bounds', 'n v'),
    ('Separation', 'separation_unique', 'p h'),
    ('Separation', 'separation_count_one', 'n'),
    ('Separation', 'ranked_parent_count', 'n'),
    ('Separation', 'rejection_success_probability', 'n'),
]
CYCLIC = [
    ('Cyclic', 'root_component_count', '(a := a) (S := S)'),
    ('Cyclic', 'empty_A_count', '(a := a)'),
    ('Cyclic', 'tree_count_recurrence', '(a := a) (S := S)'),
    ('CyclicTransport', 'BCount_parentCount', '(a := a) (S := S)'),
    ('CyclicTransport', 'ACount_parentCount', '(a := a) (S := S)'),
    ('CyclicTransport', 'BCount_mobius', '(a := a) (S := S)'),
    ('CyclicTransport', 'ACount_mobius', '(a := a) (S := S)'),
    ('CyclicTransport', 'cyclic_self_reduction_uniform', 'a p hp'),
]
PROFILE = [
    ('ProfileTwo', 'two_profile_equivalence', 'u v H'),
    ('ProfileTwo', 'assemble_parts', 'u v H p hp'),
    ('ProfileTwo', 'root_capacity_card', 'u v g'),
    ('ProfileTwo', 'two_profile_count', 'u v H'),
    ('ProfileZero', 'zero_graft_equivalence', 'f hn hpos'),
    ('ProfileZero', 'joinZero_parts', 'f hn hpos p hp'),
    ('ProfileZero', 'zero_graft_count', 'f hn hpos'),
    ('ProfileZero', 'full_profile_equivalence', 'u v H'),
    ('ProfileZero', 'full_profile_count', 'u v H'),
    ('ProfileZero', 'full_profile_uniform_mass', 'u v H'),
]


def main():
    header = '''
open scoped BigOperators
open PPMSubset
namespace PPMSubsetChallenge
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

'''
    challenge = 'import PPMSubset.Defs\nimport PPMSubset.CyclicTransportDefs\nimport PPMSubset.ProfileDefs\n' + header
    solution = 'import PPMSubset.Separation\nimport PPMSubset.CyclicTransport\nimport PPMSubset.ProfileZero\n' + header
    for targets, namespace in ((DAG, 'PPMSubset'), (CYCLIC, 'PPMSubset.Cyclic'),
                               (PROFILE, 'PPMSubset.Profile')):
        if targets is CYCLIC:
            extra = '''
section CyclicTargets
open PPMSubset.Cyclic
local instance (P : Prop) : Decidable P := Classical.propDecidable P
variable {a : Option α → Finset α → Prop} {S : Finset α}

'''
            challenge += extra
            solution += extra
        if targets is PROFILE:
            extra = '''
end CyclicTargets
section ProfileTargets
open PPMSubset.Profile
local instance (P : Prop) : Decidable P := Classical.propDecidable P
variable {γ σ : Type*} [Fintype γ] [DecidableEq γ]

'''
            challenge += extra
            solution += extra
        for module, name, args in targets:
            source = (LEAN / f'PPMSubset/{module}.lean').read_text()
            m = re.search(r'\btheorem ' + name + r'\b([\s\S]*?)\s*:=', source)
            assert m, name
            sig = 'theorem ' + name + m[1].rstrip()
            challenge += sig + ' := by\n  sorry\n\n'
            solution += sig + ' := by\n  exact ' + namespace + '.' + name + ' ' + args + '\n\n'
    challenge += 'end ProfileTargets\nend\nend PPMSubsetChallenge\n'
    solution += 'end ProfileTargets\nend\nend PPMSubsetChallenge\n'
    (PALOMAR / 'Challenge.lean').write_text(challenge)
    (PALOMAR / 'Solution.lean').write_text(solution)
    names = ['PPMSubsetChallenge.' + t[1] for t in DAG + CYCLIC + PROFILE]
    config = {'challenge_module': 'PPMSubset.Challenge',
              'solution_module': 'PPMSubset.Solution',
              'theorem_names': names, 'definition_names': [],
              'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
              'enable_nanoda': True}
    (PALOMAR / 'comparator.json').write_text(json.dumps(config, indent=2) + '\n')
    (LEAN / 'scripts/Audit.lean').write_text('import PPMSubset.Solution\n\n' +
                                          '\n'.join('#print axioms ' + n for n in names) + '\n')
    (LEAN / 'PPMSubset.lean').write_text('import PPMSubset.Separation\nimport PPMSubset.CyclicTransport\nimport PPMSubset.ProfileZero\n')
    print('Generated', len(names), 'identical target signatures')


if __name__ == '__main__':
    main()
