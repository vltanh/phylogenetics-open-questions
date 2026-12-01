#!/usr/bin/env python3
"""Generate or verify independent Palomar statements, shared definitions, and audit list.

This is a source consistency check, not a Lean elaborator or kernel check.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Finite', 'l1_affinity', 'p q'),
    ('Finite', 'l1_push_le', 'p q f'),
    ('Finite', 'finite_code_bound', 'p q bad code hp hq a R ha hR hsep'),
    ('Types', 'mass_eq_of_typeCode_eq', 'p n x y h'),
    ('Types', 'card_code', 'A n'),
    ('Types', 'affinity_data', 'p q n'),
    ('Types', 'multilocus_affinity_bound', 'p q bad n a R ha hR hsep'),
    ('Types', 'multilocus_marginal_bound', 'p q bad f n a δ ha hδ hδ2 hgap'),
    ('Types', 'typeCount_le_polynomial', 'A n'),
    ('Types', 'polynomial_geometric_limit', 'd hr hr1'),
    ('Mixture', 'integrated_first_site', 'μ k hm m a'),
    ('Mixture', 'integrated_push_first', 'μ k hm m'),
    ('Certificates', 'det_lipschitz', 'M N d hM hN hMN'),
    ('Certificates', 'determinant_gap', 'p q events hc hd hq'),
    ('Certificates', 'symmetry_separation', 'p q s t hq'),
    ('Certificates', 'symmetry_determinant_separation', 'p q events₁ events₂ hq'),
    ('Certificates', 'symmetry_determinant_gap', 'p q events₁ events₂ hc hd hq'),
    ('JC', 'jc_pair_pruning', 'a b i'),
    ('JC', 'jc_pair_laplace', 'hc s'),
    ('JC', 'jc_agreement_integral', 'hc s i'),
    ('JC', 'jc_agreement_gap', 'hc s t'),
    ('JC', 'jc_agreement_gap_pos', 'hc hst'),
    ('Main', 'uniform_rank_gap', 'p q which events hc hp hq'),
    ('Main', 'integrated_rank_bound', 'μ₀ k₀ hm₀ μ k hm bad m n a δ ha hδ hδ2 hc hcert'),
    ('Main', 'integrated_symmetry_bound', 'μ₀ k₀ hm₀ μ k hm bad m n a δ ha hδ hδ2 hcert'),
    ('Main', 'integrated_certified_bound', 'μ₀ k₀ hm₀ μ k hm bad m n a δ ha hδ hδ2 hcert'),
    ('Main', 'block_card', 'm'),
    ('Main', 'log_tolerance_factor', 'T r N e'),
    ('Main', 'exponential_envelope', 'T δ e N hT hδ hδ2'),
    ('Main', 'polynomial_exponential_envelope', 'd N c hc'),
]

def statement(module, name):
    text = (ROOT / 'Multilocus' / (module + '.lean')).read_text()
    match = re.search(r'^theorem ' + re.escape(name) + r'\b.*? := by\n', text, re.M | re.S)
    if match is None:
        raise ValueError('Cannot locate theorem header: ' + name)
    return match[0][:-len(' := by\n')]

def generated():
    defs = (ROOT / 'Multilocus/Defs.lean').read_text()
    shared = defs[defs.index('-- BEGIN SHARED DEFINITIONS'):defs.index('-- END SHARED DEFINITIONS') + len('-- END SHARED DEFINITIONS')]
    preamble = '''namespace MultilocusChallenge
open Multilocus MeasureTheory Set
open scoped BigOperators
open scoped Classical
variable {A B G : Type*} [Fintype A] [Fintype B] [MeasurableSpace G]
'''
    imports = '\n'.join(line for line in defs.splitlines() if line.startswith('import Mathlib.'))
    challenge = imports + '\n\n' + shared + '\n\n' + preamble
    solution = 'import Multilocus.Main\n\n' + preamble
    for module, name, args in TARGETS:
        sig = statement(module, name)
        challenge += '\n' + sig + ' := by\n  sorry\n'
        solution += '\n' + sig + ' := by\n  exact Multilocus.' + name + ' ' + args + '\n'
    challenge += '\nend MultilocusChallenge\n'
    solution += '\nend MultilocusChallenge\n'
    audit = 'import Multilocus.Main\nimport Multilocus.Solution\n\n'
    for _, name, _ in TARGETS:
        audit += '#print axioms Multilocus.' + name + '\n'
        audit += '#print axioms MultilocusChallenge.' + name + '\n'
    comparator = {
        'challenge_module': 'Multilocus.Challenge',
        'solution_module': 'Multilocus.Solution',
        'theorem_names': ['MultilocusChallenge.' + n for _, n, _ in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    return {
        ROOT / 'palomar/Multilocus/Challenge.lean': challenge,
        ROOT / 'palomar/Multilocus/Solution.lean': solution,
        ROOT / 'scripts/Audit.lean': audit,
        ROOT / 'palomar/Multilocus/comparator.json': json.dumps(comparator, indent=2) + '\n',
    }

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for path, value in generated().items():
        if args.check:
            assert path.read_text() == value, f'{path}: regenerate package'
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(value)
    holes = re.compile(r'\b(sorry|admit|axiom|native_decide)\b')
    for path in list((ROOT / 'Multilocus').glob('*.lean')) + [ROOT / 'palomar/Multilocus/Solution.lean']:
        # Strip comments, while preserving source proof bodies for the scan.
        source = re.sub(r'/\-.*?\-/', '', path.read_text(), flags=re.S)
        source = re.sub(r'--[^\n]*', '', source)
        assert not holes.search(source), f'Forbidden proof token: {path}'
    print(json.dumps({'targets': len(TARGETS), 'shared_definitions': 'exact',
        'statements': 'exact', 'proof_holes_outside_challenge': 0}, indent=2))

if __name__ == '__main__':
    main()
