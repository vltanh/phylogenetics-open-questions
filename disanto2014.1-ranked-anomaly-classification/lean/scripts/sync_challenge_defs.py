#!/usr/bin/env python3
"""Regenerate or check standalone Palomar definitions and exact theorem statements.

Only Defs/Main are authoritative. Challenge imports Mathlib alone and repeats Defs
under its original namespace; Solution imports those definitions through Main.
Both have exactly the same wrapper theorem statements. This script does not run Lean.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
TARGET = ROOT / 'palomar/CutAnomaly'
ARGS = {
    'fractional_selection_bound': 'a w pick t hw hin hout hmass',
    'prefix_selection_bound': 'a w k ha hw hmass',
    'admissible_prefix_bound': 'a k selected ha hcard',
    'population_rate_telescope': 'c d',
    'forest_rate_telescope': 'c d',
    'prefix_hazard_bound': 'a w pick t Q hw hin hout hmass',
    'density_domination': 'validS validG qS qG duration hvalid hduration hrate',
    'integrated_density_domination': 'μ validS validG qS qG duration hvalid hduration hrate',
    'exclusive_region_gap': 'μ f g h hg hpoint',
    'adjacent_exchange_gain': 'C R a b hC hab hRb',
    'short_length_bound': 'ε h0 hhalf',
    'long_completion_budget': 'e Δ he hΔ',
    'finite_witness_budget': 'Δ B m ε bad pS pG qS qG hΔ hB hm hε hbad hgap hS hG',
    'six_cut_obstruction': '',
    'six_exact_probabilities': '',
    'six_recipe_margin': '',
}

def expected():
    defs = (ROOT / 'CutAnomaly/Defs.lean').read_text()
    body = defs.split('namespace CutAnomaly\n', 1)[1].rsplit('\nend CutAnomaly', 1)[0]
    main = (ROOT / 'CutAnomaly/Main.lean').read_text()
    statements = re.findall(r'^(theorem (\w+)\b.*? := by)\n', main, flags=re.M | re.S)
    assert [name for _, name in statements] == list(ARGS), 'Theorem manifest changed'
    shared = '\nnamespace CutAnomaly\n' + body + '\nend CutAnomaly\n'
    wrapper = '\nnamespace CutAnomalyChallenge\nopen CutAnomaly MeasureTheory\nopen scoped BigOperators ENNReal\n\n'
    challenge = 'import Mathlib\n\n/- Standalone definitions and specifications; generated. -/\n' + shared + wrapper
    solution = 'import CutAnomaly.Main\n\n/- Identical specification, using the original definitions from Main; generated. -/\n' + wrapper
    for header, name in statements:
        challenge += header + '\n  sorry\n\n'
        solution += header + '\n  exact CutAnomaly.' + name + (' ' + ARGS[name] if ARGS[name] else '') + '\n\n'
    challenge += 'end CutAnomalyChallenge\n'
    solution += 'end CutAnomalyChallenge\n'
    comparator = {
        'challenge_module': 'CutAnomaly.Challenge',
        'solution_module': 'CutAnomaly.Solution',
        'theorem_names': ['CutAnomalyChallenge.' + name for name in ARGS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    audit = 'import CutAnomaly.Main\n' + ''.join('#print axioms CutAnomaly.' + name + '\n' for name in ARGS)
    return {
        TARGET / 'Challenge.lean': challenge,
        TARGET / 'Solution.lean': solution,
        TARGET / 'comparator.json': json.dumps(comparator, indent=2) + '\n',
        ROOT / 'scripts/Audit.lean': audit,
    }

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check', action='store_true')
    args = ap.parse_args()
    for path, content in expected().items():
        if args.check:
            assert path.read_text() == content, str(path) + ': specification differs'
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    for path in [ROOT / 'CutAnomaly/Defs.lean', ROOT / 'CutAnomaly/Main.lean', TARGET / 'Solution.lean']:
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', path.read_text()), str(path)
    print('16 exact statement/definition matches; implementation contains no proof holes; Lean not run.')

if __name__ == '__main__':
    main()
