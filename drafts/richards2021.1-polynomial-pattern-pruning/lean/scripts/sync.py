#!/usr/bin/env python3
"""Rebuild/check independent Palomar sources without invoking Lean.

Challenge retains every definition and declaration header, replacing only the
33 configured target proofs with deliberate holes. Supporting proofs remain intact. Solution contains the complete independent proof
source and imports only Mathlib. Namespace/section binders are preserved.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ['Defs', 'Generator', 'Filtration', 'Spectral', 'Pruning', 'Bridge', 'RootBounds', 'Support', 'Cost', 'Laplace', 'Symbolic']
TARGETS = ['state_card_le', 'move_lowers', 'sum_move_weights', 'lambda_strictMono', 'generator_diagonal', 'sum_generator_row', 'generator_annihilator', 'spectralPolynomial_natDegree_le', 'actual_generator_spectral', 'actual_edge_spectral', 'rootMoment_succ_stable', 'rootMoment_recurrence', 'rootMoment_bounds', 'prune_eq_expansion', 'site_probability_eq_expansion', 'expansion_length', 'evolve_preserves_support', 'prune_support', 'convolution_has_no_truncation', 'CostShape.forkWork_bound', 'CostShape.normalized_work_bound', 'retained_subtree_capacity', 'waitKernel_integral', 'productKernel_integral', 'priorDensity_integral', 'finite_exponential_prior_integral', 'exponentialMonomial_mul', 'priorExpansion_correct', 'prior_site_probability_expansion', 'actual_prior_integral', 'exponentialMonomial_finite_product', 'actual_alignment_expansion', 'actual_alignment_prior_integral']
THEOREM = re.compile(r'(?m)^(?:@\[[^\n]*\]\s+)?(?:theorem|lemma)\s+([A-Za-z_][\w\']*)')

def proof_start(source, start):
    """Find the theorem assignment, skipping named arguments in its type."""
    depth = 0
    for i in range(start, len(source) - 1):
        c = source[i]
        if c in '([{':
            depth += 1
        elif c in ')]}':
            depth -= 1
        elif source.startswith(':=', i) and depth == 0:
            return i
    raise AssertionError('missing top-level theorem proof')

def holes(source):
    selected = {name.rsplit('.', 1)[-1] for name in TARGETS}
    for match in reversed(list(THEOREM.finditer(source))):
        if match[1] not in selected:
            continue
        proof = proof_start(source, match.end())
        following = re.search(r'\n(?=\S)', source[proof + 2:])
        end = len(source) if following is None else proof + 2 + following.start() + 1
        source = source[:proof] + ':= by\n  sorry\n\n' + source[end:]
    return source

def strip_comments(source):
    source = re.sub(r'/\-[\s\S]*?\-/', '', source)
    return re.sub(r'--[^\n]*', '', source)

def produce():
    source = 'import Mathlib\n\n'
    locations = {}
    for module in MODULES:
        part = (ROOT / 'PatternPruning' / f'{module}.lean').read_text()
        for name in THEOREM.findall(part):
            qualified = 'CostShape.'+name if module == 'Cost' and name in {
                'leaves_positive','vertices_identity','sixth_power_cross','forkWork_bound',
                'fourthWork_bound_aux','fourthWork_bound','normalized_work_bound'} else name
            locations[qualified] = module
        part = re.sub(r'(?m)^import [^\n]*\n', '', part)
        source += f'/- Source module: PatternPruning.{module} -/\n' + part.strip() + '\n\n'
    for name in TARGETS:
        assert name in locations, name
    assert not re.search(r'\b(sorry|axiom|admit)\b', strip_comments(source))
    source = source.replace('namespace PatternPruning\n', 'namespace PatternPruningChallenge\n')
    source = source.replace('end PatternPruning\n', 'end PatternPruningChallenge\n')
    source = source.rstrip() + '\n'
    challenge = holes(source).rstrip() + '\n'
    assert len(TARGETS) == challenge.count('  sorry\n')
    config = dict(challenge_module='PatternPruning.Challenge', solution_module='PatternPruning.Solution',
                  theorem_names=['PatternPruningChallenge.' + x for x in TARGETS], definition_names=[],
                  permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'], enable_nanoda=True)
    audit = 'import PatternPruning.Main\n\n'
    audit += '\n'.join('#print axioms PatternPruning.' + x for x in TARGETS) + '\n'
    base = ROOT / 'palomar' / 'PatternPruning'
    return {
        base / 'Solution.lean': source,
        base / 'Challenge.lean': challenge,
        base / 'comparator.json': json.dumps(config, indent=2) + '\n',
        ROOT / 'scripts' / 'Audit.lean': audit,
        ROOT / 'scripts' / 'targets.json': json.dumps(
            {x: 'PatternPruning/' + locations[x] + '.lean' for x in TARGETS}, indent=2) + '\n'
    }, len(locations)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    products, declarations = produce()
    for path, value in products.items():
        if args.check:
            assert path.read_text() == value, f'Out of sync: {path}'
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(value)
    print(json.dumps(dict(main_targets=len(TARGETS), all_declaration_headers=declarations,
                          definitions_and_proofs_synchronized=True, lean_compiled_by_this_static_check=False)))

if __name__ == '__main__':
    main()
