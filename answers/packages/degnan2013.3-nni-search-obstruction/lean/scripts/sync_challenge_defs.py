#!/usr/bin/env python3
"""Generate/check standalone Palomar definitions and exact theorem interfaces.

The Challenge declares the implementation's definitions under their original
names in an independent environment. The Solution imports those same names.
This matters for inductive EditPath and structure Block, which must not be
duplicated under a different namespace and then presumed definitionally equal.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    'witness_incompatibility': '',
    'compatible_image_iff': 'f hf a b',
    'witnessed_marker_absent': 'f hf family hfamily i hw b hb',
    'missing_one_step': 'm a b h',
    'missing_path_bound': 'h m',
    'marker_path_bound': 'mark hinj lost hp hin hout',
    'block_valid': 'hx hy',
    'block_first_event_identity': 'x y',
    'distribution_pgf': 'bs z',
    'coefficient_correct': 'bs k',
    'cdf_coefficients': 'bs k',
    'distribution_nonnegative': 'bs h',
    'distribution_normalized': 'bs h',
    'cdf_pgf_bound': 'p hp k hz',
    'half_tail_bound': 'bs h k',
    'explicit_constants': '',
    'linear_radius_bound': 'r',
    'finite_union_bound': 'w hw event c hc',
    'lower_score_bound': 'w hw lower distance h k',
    'mode_persists': 'p q g ε hgap hε hsmall p\u2032 q\u2032 hp hq',
}
# Lean source uses ASCII apostrophes in these two binder names.
TARGETS['mode_persists'] = "p q g ε hgap hε hsmall p' q' hp hq"

def render(solution):
    if solution:
        text = 'import NNISearch.Main\n\n'
    else:
        text = (ROOT / 'NNISearch/Defs.lean').read_text() + '\n'
    text += 'namespace NNISearchChallenge\nopen NNISearch\nopen scoped BigOperators\n\n'
    main = (ROOT / 'NNISearch/Main.lean').read_text()
    for name, args in TARGETS.items():
        match = re.search(r'^theorem ' + name + r'\b[\s\S]*? := by\n', main, re.M)
        if match is None:
            raise RuntimeError(f'Missing theorem {name}')
        text += match.group(0)
        text += ('  exact NNISearch.' + name + (' ' + args if args else '')
                 if solution else '  sorry') + '\n\n'
    return text + 'end NNISearchChallenge\n'

def artifacts():
    out = ROOT / 'palomar/NNISearch'
    yield out / 'Challenge.lean', render(False)
    yield out / 'Solution.lean', render(True)
    yield out / 'comparator.json', json.dumps({
        'challenge_module': 'NNISearch.Challenge',
        'solution_module': 'NNISearch.Solution',
        'theorem_names': ['NNISearchChallenge.' + n for n in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }, indent=2) + '\n'
    yield ROOT / 'scripts/Audit.lean', 'import NNISearch.Solution\n\n' + ''.join(
        '#print axioms NNISearchChallenge.' + n + '\n' for n in TARGETS)

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for path, content in artifacts():
        if args.check:
            assert path.read_text() == content, f'{path.name} is out of sync'
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    print(f'{len(TARGETS)} Challenge/Solution statements and definitions synchronized.')
