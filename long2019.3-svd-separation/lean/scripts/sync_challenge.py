#!/usr/bin/env python3
"""Reproduce the Palomar statements from the actual library theorem headers."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
THEOREMS = {
    'contrast_lipschitz': 'p q',
    'pairGram_nonnegative': 'hp',
    'negative_contrast_distance': 'hp hq',
    'recode_rankDistances': 'e p r',
    'recode_ranks': 'e p',
    'flip_contrast': 'p',
    'spectral_collision_distance': 'p q hq',
    'empirical_recode': 'e data',
    'empirical_procedure_invariant': 'procedure e data',
    'jcStar_pairGram': 'b',
    'jcStar_contrast': 'b',
    'jcStar_collision': 'hb hb1',
    'obstruction_probability': 'ha ha1',
    'obstruction_marginals': 'a i',
    'obstruction_ranks': 'a',
    'obstruction_contrast': 'a',
    'obstruction_exact_Gram_distance': 'ha',
}


def expected():
    definitions = (ROOT/'SVDSeparation/Defs.lean').read_text()
    definitions = definitions.replace('namespace SVDSeparation', 'namespace SVDSeparationChallenge')
    definitions = definitions.removesuffix('end SVDSeparation\n')
    source = '\n'.join((ROOT/'SVDSeparation'/f).read_text()
                       for f in ['Main.lean', 'Recoding.lean', 'Models.lean'])
    challenge = definitions + '\n-- Statement-only obligations; Solution has no placeholders.\n'
    solution = 'import SVDSeparation.Models\n\nnamespace SVDSeparationChallenge\nopen SVDSeparation\n\n'
    for name, args in THEOREMS.items():
        match = re.search(r'^theorem '+re.escape(name)+r'\b[\s\S]*? :=', source, re.M)
        if match is None:
            raise ValueError(f'Missing theorem {name}')
        header = match.group(0)
        challenge += header + ' by\n  sorry\n\n'
        solution += header + f' by\n  exact SVDSeparation.{name} {args}\n\n'
    challenge += 'end SVDSeparationChallenge\n'
    solution += 'end SVDSeparationChallenge\n'
    config = {
        'challenge_module': 'SVDSeparation.Challenge',
        'solution_module': 'SVDSeparation.Solution',
        'theorem_names': ['SVDSeparationChallenge.'+n for n in THEOREMS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    audit = 'import SVDSeparation.Models\n\n' + ''.join(
        f'#print axioms SVDSeparation.{n}\n' for n in THEOREMS)
    return {
        ROOT/'palomar/SVDSeparation/Challenge.lean': challenge,
        ROOT/'palomar/SVDSeparation/Solution.lean': solution,
        ROOT/'palomar/SVDSeparation/comparator.json': json.dumps(config, indent=2)+'\n',
        ROOT/'scripts/Audit.lean': audit,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for path, value in expected().items():
        if args.check:
            if not path.exists() or path.read_text() != value:
                raise SystemExit(f'Out of sync: {path.relative_to(ROOT)}')
        else:
            path.write_text(value)
    print('PASS: Challenge definitions and theorem headers match the library exactly.')
