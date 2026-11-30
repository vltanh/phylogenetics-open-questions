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
MODULES = ['Defs', 'Certificate', 'Transport', 'Structure', 'Genericity']
TARGETS = [
    'model_minor_eq_certificate', 'selected_rows_bijective', 'selected_columns_injective',
    'certificate_zero_det', 'certificate_one_det', 'certificate_blocks_det_ne_zero',
    'model_minor_det_ne_zero', 'real_model_minor_det_ne_zero', 'reduced_flat_rank_sixteen',
    'reduced_flat_not_rank_ten', 'row_pendant_ne_zero', 'col_pendant_ne_zero',
    'row_pendant_det_ne_zero', 'col_pendant_det_ne_zero', 'actual_fourier_rank_sixteen',
    'walsh_det', 'walsh_pair_det_ne_zero', 'walsh_triple_det_ne_zero',
    'scaled_walsh_pair_det_ne_zero', 'site_flattening_rank_sixteen',
    'site_flattening_not_rank_ten', 'invertible_leaf_transport', 'representative_cases',
    'symmetric_pair_rank_le_ten', 'cherry_with_leaf_channels_rank_le_ten',
    'marginal_as_product', 'marginal_rank_le', 'full_rank_lifts_from_marginal',
    'nonzero_minor_near', 'full_rank_near',
    'analytic_nonzero_dense', 'analytic_full_rank_dense']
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
        part = (ROOT / 'QuintetRank' / f'{module}.lean').read_text()
        for name in THEOREM.findall(part):
            locations[name] = module
        part = re.sub(r'(?m)^import [^\n]*\n', '', part)
        source += f'/- Source module: QuintetRank.{module} -/\n' + part.strip() + '\n\n'
    for name in TARGETS:
        assert name in locations, name
    assert not re.search(r'\b(sorry|axiom|admit)\b', strip_comments(source))
    source = source.replace('namespace QuintetRank\n', 'namespace QuintetRankChallenge\n')
    source = source.replace('end QuintetRank\n', 'end QuintetRankChallenge\n')
    source = source.rstrip() + '\n'
    challenge = holes(source).rstrip() + '\n'
    assert len(THEOREM.findall(source)) == challenge.count('  sorry\n')
    config = dict(challenge_module='QuintetRank.Challenge', solution_module='QuintetRank.Solution',
                  theorem_names=['QuintetRankChallenge.' + x for x in TARGETS], definition_names=[],
                  permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'], enable_nanoda=True)
    audit = 'import QuintetRank.Genericity\n\n'
    audit += '\n'.join('#print axioms QuintetRank.' + x for x in TARGETS) + '\n'
    base = ROOT / 'palomar' / 'QuintetRank'
    return {
        base / 'Solution.lean': source,
        base / 'Challenge.lean': challenge,
        base / 'comparator.json': json.dumps(config, indent=2) + '\n',
        ROOT / 'scripts' / 'Audit.lean': audit,
        ROOT / 'scripts' / 'targets.json': json.dumps(
            {x: 'QuintetRank/' + locations[x] + '.lean' for x in TARGETS}, indent=2) + '\n'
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
