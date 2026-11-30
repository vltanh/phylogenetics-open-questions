#!/usr/bin/env python3
"""Rebuild/check independent Palomar sources without invoking Lean.

Challenge retains every definition and declaration header, but replaces theorem
proofs with deliberate holes. Solution contains the complete independent proof
source and imports only Mathlib. Namespace/section binders are preserved.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ['Defs', 'FiniteMean', 'Coalescent', 'Edges', 'Paths', 'Bounds',
           'Sampling', 'Concentration', 'NeighborJoining']
TARGETS = [
    'variance_identity', 'single_floor', 'single_gt_of_parent', 'single_gt_of_rate',
    'mixture_gain_identity', 'nextFactor_equality_iff', 'rootFactor_one_iff',
    'nextFactor_one_iff', 'population_edge_zero_iff', 'population_edge_nonneg',
    'ancestralFactor_one_iff', 'positive_edge_from_informative_root',
    'pair_factorization', 'metricPath_telescope', 'constructed_pair_metric',
    'equilibrium_bounds', 'ancestralFactor_interval', 'uniform_internal_lower',
    'uniform_pair_lower', 'log_stability', 'four_point_stability',
    'failure_from_coordinate_tails', 'sum_modes_four_point',
    'weighted_centered_subgaussian', 'weighted_hoeffding',
    'weighted_hoeffding_effective_loci', 'weighted_hoeffding_union',
    'metal_correlation_hoeffding', 'nj_row_shift', 'nj_q_shift',
    'nj_reduction_shift', 'pendant_shift_preserves_error']
THEOREM = re.compile(r'(?m)^(?:@\[[^\n]*\]\s+)?(?:theorem|lemma)\s+([A-Za-z_][\w\']*)')

def holes(source):
    for match in reversed(list(THEOREM.finditer(source))):
        proof = source.index(':=', match.end())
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
        part = (ROOT / 'RandomRates' / f'{module}.lean').read_text()
        for name in THEOREM.findall(part):
            locations[name] = module
        part = re.sub(r'(?m)^import [^\n]*\n', '', part)
        source += f'/- Source module: RandomRates.{module} -/\n' + part.strip() + '\n\n'
    for name in TARGETS:
        assert name in locations, name
    assert not re.search(r'\b(sorry|axiom|admit)\b', strip_comments(source))
    source = source.replace('namespace RandomRates\n', 'namespace RandomRatesChallenge\n')
    source = source.replace('end RandomRates\n', 'end RandomRatesChallenge\n')
    source = source.rstrip() + '\n'
    challenge = holes(source).rstrip() + '\n'
    assert len(THEOREM.findall(source)) == challenge.count('  sorry\n')
    config = dict(challenge_module='RandomRates.Challenge', solution_module='RandomRates.Solution',
                  theorem_names=['RandomRatesChallenge.' + x for x in TARGETS], definition_names=[],
                  permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'], enable_nanoda=True)
    audit = 'import RandomRates.NeighborJoining\n\n'
    audit += '\n'.join('#print axioms RandomRates.' + x for x in TARGETS) + '\n'
    base = ROOT / 'palomar' / 'RandomRates'
    return {
        base / 'Solution.lean': source,
        base / 'Challenge.lean': challenge,
        base / 'comparator.json': json.dumps(config, indent=2) + '\n',
        ROOT / 'scripts' / 'Audit.lean': audit,
        ROOT / 'scripts' / 'targets.json': json.dumps(
            {x: 'RandomRates/' + locations[x] + '.lean' for x in TARGETS}, indent=2) + '\n'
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
                          definitions_and_proofs_synchronized=True, lean_compiled=False)))

if __name__ == '__main__':
    main()
