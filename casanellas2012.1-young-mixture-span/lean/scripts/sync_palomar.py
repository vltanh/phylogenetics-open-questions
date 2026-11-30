#!/usr/bin/env python3
"""Independent Challenge definitions and identical explicitly bound target signatures.
No Lean command is run. Challenge and Solution must be compiled separately.
"""
from pathlib import Path
import argparse
import json
import re
ROOT = Path(__file__).resolve().parents[1]
ORBIT = '{B C I : Type} [Fintype B] [Fintype C] [Fintype I]'
FIELD = '{B C I K : Type} [Fintype B] [Fintype C] [Fintype I] [Field K]'
FULL = '{B C I K : Type} [Fintype B] [Nonempty B] [Fintype C] [Fintype I] [Nonempty I] [Field K] [CharZero K]'
REAL = '{B C I : Type} [Fintype B] [Nonempty B] [Fintype C] [Fintype I] [Nonempty I]'
SEMIRING = '{B K : Type} [Fintype B] [CommSemiring K]'
FOUR = '{I K : Type} [Fintype I] [Nonempty I] [Field K] [CharZero K]'
TARGETS = [
    ('ColorOrbits', 'pattern_eq_iff_young_orbit', 'pattern_eq_iff_young_orbit', 'color w x', ORBIT),
    ('ColorOrbits', 'invariant_iff_pattern_constant', 'invariant_iff_pattern_constant', 'color p', FIELD),
    ('PatternBasis', 'flag_atom_expansion', 'flag_atom_expansion', 'color p', FIELD),
    ('PatternBasis', 'atom_from_flag', 'atom_from_flag', 'color p', FIELD),
    ('PatternBasis', 'atoms_linearIndependent', 'atoms_linearIndependent', 'color', FIELD),
    ('PatternBasis', 'invariant_atom_expansion', 'invariant_atom_expansion', 'color f hf rep hrep', FIELD),
    ('TreeModel', 'Tree.distribution_invariant', 'distribution_invariant', 'G T e π θ hπ hθ', SEMIRING),
    ('TreeModel', 'Tree.proper_edge_bound', 'proper_edge_bound', 'T hT', ''),
    ('Construction', 'flag_realized', 'flag_realized', 'color p', FULL),
    ('Construction', 'flag_realized_nonnegative', 'flag_realized_nonnegative', 'color p', REAL),
    ('Main', 'young_mixtureSpan_eq_fixedSpace', 'young_mixtureSpan_eq_fixedSpace', 'color', FULL),
    ('Main', 'mixtureSpan_membership', 'mixtureSpan_membership', 'color f', FULL),
    ('Main', 'young_mixture_dimension', 'young_mixture_dimension', 'color', FULL),
    ('Main', 'positive_model_representation', 'positive_model_representation', 'M hM',
     '{B I : Type} [Fintype B] [Nonempty B] [Fintype I]'),
    ('Main', 'young_positiveSpan_eq_fixedSpace', 'young_positiveSpan_eq_fixedSpace', 'color', REAL),
    ('Main', 'young_positive_dimension', 'young_positive_dimension', 'color', REAL),
    ('Affine', 'Tree.distribution_total', 'distribution_total', 'T e π θ hπ hθ', SEMIRING),
    ('Affine', 'young_positive_affine', 'young_positive_affine', 'color f', ''),
    ('Main', 'threeOne_mixtureSpan', 'threeOne_mixtureSpan', '', FOUR),
    ('Main', 'twoTwo_mixtureSpan', 'twoTwo_mixtureSpan', '', FOUR),
]

def header(module, original, target, context):
    text = (ROOT / 'YoungMixtures' / (module + '.lean')).read_text()
    name = original.rsplit('.', 1)[-1]
    matches = list(re.finditer(r'^theorem ' + re.escape(name) + r'\b([\s\S]*?)\s*:=', text, re.M))
    if len(matches) != 1:
        raise ValueError((module, original, len(matches)))
    return 'theorem ' + target + (' ' + context if context else '') + matches[0].group(1).rstrip()

def generated():
    defs = (ROOT / 'YoungMixtures/Defs.lean').read_text()
    common = '\nnamespace YoungMixturesChallenge\n\nopen YoungMixtures\nopen scoped BigOperators Classical\n\n'
    challenge = ('/-! Generated independent mathematical definitions and intentional target holes.\n'
                 'Do not import Solution. -/\n' + defs + common)
    solution = ('import YoungMixtures.Affine\n\n/-! Generated source proofs with identical target signatures.\n'
                'Do not import Challenge. These drafts have not been compiled. -/\n\nnoncomputable section\n' + common)
    for module, original, target, args, context in TARGETS:
        sig = header(module, original, target, context)
        challenge += sig + ' := by\n  sorry\n\n'
        solution += sig + ' := by\n  exact YoungMixtures.' + original + (' ' + args if args else '') + '\n\n'
    challenge += 'end YoungMixturesChallenge\n'
    solution += 'end YoungMixturesChallenge\n'
    config = {
        'challenge_module': 'YoungMixtures.Challenge',
        'solution_module': 'YoungMixtures.Solution',
        'theorem_names': ['YoungMixturesChallenge.' + t[2] for t in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    audit = 'import YoungMixtures.Affine\nimport YoungMixtures.Solution\n\n'
    audit += '/-! Prepared transitive axiom audit. Not executed. -/\n\n'
    for _, original, target, _, _ in TARGETS:
        audit += '#print axioms YoungMixtures.' + original + '\n'
        audit += '#print axioms YoungMixturesChallenge.' + target + '\n'
    return {
        ROOT / 'palomar/YoungMixtures/Challenge.lean': challenge,
        ROOT / 'palomar/YoungMixtures/Solution.lean': solution,
        ROOT / 'palomar/YoungMixtures/comparator.json': json.dumps(config, indent=2) + '\n',
        ROOT / 'scripts/Audit.lean': audit,
    }

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for path, content in generated().items():
        if args.check:
            assert path.read_text() == content, path
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    print(f'{len(TARGETS)} targets synchronized; explicit binders identical; Lean not run.')
if __name__ == '__main__':
    main()
