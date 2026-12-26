#!/usr/bin/env python3
"""Generate/check independent Palomar definitions, statements and proof source."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ['Defs', 'Parsimony', 'Matching', 'Hierarchy', 'Main', 'Binary', 'Profile']
TARGETS = [
    'pair_character_cost', 'mrp_score_identity',
    'minimum_mrp_score', 'optimizer_characterization',
    'split_number', 'forced_clade_minimum', 'clade_cost_decomposition', 'clade_possible_iff',
    'forbidden_pair_minimum', 'strict_consensus_characterization',
    'exists_binary_refinement', 'matching_binary_avoiding', 'binary_optimal_iff',
    'binary_minimum_mrp_score', 'binary_forced_clade_minimum',
    'binary_forbidden_pair_minimum', 'binary_clade_possible_iff',
    'binary_strict_consensus_characterization',
    'star_matching_source', 'source_clusters_eq_cherries', 'profile_score_bridge',
    'profile_weight_nonnegative', 'pair_sources_realize',
]


def body(module):
    text = (ROOT / 'CherryMRP' / (module + '.lean')).read_text()
    return text.split('namespace CherryMRP', 1)[1].rsplit('end CherryMRP', 1)[0].strip()


def outputs():
    bodies = {m: body(m) for m in MODULES}
    source = '\n\n'.join(bodies.values())
    headers = []
    for name in TARGETS:
        match = re.search(r'^theorem ' + re.escape(name) + r'\b[\s\S]*? := by', source, re.M)
        if not match:
            raise ValueError('missing theorem header: ' + name)
        headers.append(match.group(0) + '\n  sorry')
    prefix = 'import Mathlib\n\nnamespace CherryMRPChallenge\n\n'
    suffix = '\n\nend CherryMRPChallenge\n'
    solution = prefix + source + suffix
    challenge = (prefix + bodies['Defs'] + '\n\nnoncomputable section\n' +
                 'open scoped BigOperators\nvariable {α : Type*} [DecidableEq α]\n\n' +
                 '\n\n'.join(headers) + '\n\nend' + suffix)
    config = {
        'challenge_module': 'CherryMRP.Challenge',
        'solution_module': 'CherryMRP.Solution',
        'theorem_names': ['CherryMRPChallenge.' + n for n in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    return {
        ROOT / 'palomar/CherryMRP/Challenge.lean': challenge,
        ROOT / 'palomar/CherryMRP/Solution.lean': solution,
        ROOT / 'palomar/CherryMRP/comparator.json': json.dumps(config, indent=2) + '\n',
        ROOT / 'scripts/Audit.lean': 'import CherryMRP.Profile\n\n' +
            '\n'.join('#print axioms CherryMRP.' + n for n in TARGETS) + '\n',
    }


def check_admissions():
    paths = list((ROOT / 'CherryMRP').glob('*.lean')) + [ROOT / 'palomar/CherryMRP/Solution.lean']
    for path in paths:
        source = path.read_text()
        # Source files contain no nested comments; this is a lexical check,
        # not Lean elaboration or dependency inspection.
        source = re.sub(r'/\-[\s\S]*?\-/', '', source)
        source = re.sub(r'--[^\n]*', '', source)
        assert not re.search(r'\b(sorry|admit|axiom|sorryAx)\b', source), path
        assert not re.search(r'\b(native_decide|unsafe)\b', source), path


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for path, expected in outputs().items():
        if args.check:
            assert path.read_text() == expected, 'source drift: ' + str(path)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    check_admissions()
    print(f'{len(TARGETS)} synchronized targets; source admission check passed; Lean not compiled')
