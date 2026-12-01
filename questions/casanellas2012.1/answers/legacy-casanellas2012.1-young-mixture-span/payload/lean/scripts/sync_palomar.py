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
    ('ThreeLeaves', 'Tree.three_leaf_star', 'three_leaf_star', 'G T hT hcard θ hθ c', SEMIRING),
    ('JohnsonAutomorphisms', 'Johnson.johnson_two_closed', 'johnson_two_closed', 'q σ hσ', ''),
    ('JohnsonAutomorphisms', 'Johnson.johnson_pair_orbit_closed', 'johnson_pair_orbit_closed', 'q σ hσ', ''),
    ('JohnsonSpan', 'Johnson.johnson_membership', 'johnson_membership', 'q f', '{K : Type} [Field K] [CharZero K]'),
    ('JohnsonSpan', 'Johnson.johnson_fixed_dimension', 'johnson_fixed_dimension', 'q', '{K : Type} [Field K] [CharZero K]'),
    ('JohnsonSpan', 'Johnson.johnson_mixture_dimension', 'johnson_mixture_dimension', 'q', '{K : Type} [Field K] [CharZero K]'),
    ('JohnsonWitness', 'Johnson.johnson_mixture_ne_fixed', 'johnson_mixture_ne_fixed', 'q', ''),
    ('JohnsonWitness', 'Johnson.positive_probability_counterexample', 'positive_probability_counterexample', 'q', ''),
    ('JohnsonPositive', 'Johnson.johnson_positiveSpan_eq_mixtureSpan', 'johnson_positiveSpan_eq_mixtureSpan', 'q', ''),
    ('JohnsonPositive', 'Johnson.johnson_positive_dimension', 'johnson_positive_dimension', 'q', ''),
    ('JohnsonPositive', 'Johnson.johnson_positive_affine', 'johnson_positive_affine', 'q f', ''),
]

def extract_signature(text, name):
    """Find the theorem-body delimiter outside every binder/term delimiter.

    Named arguments such as `(I := I)` are part of the statement. A regex
    stopping at the first `:=` silently truncates such headers.
    """
    starts = list(re.finditer(r'^theorem ' + re.escape(name) + r'\b', text, re.M))
    if len(starts) != 1:
        raise ValueError((name, len(starts)))
    start = starts[0].end()
    stack = []
    closing = {')':'(', ']':'[', '}':'{', '⟩':'⟨'}
    depth = 0
    i = start
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and text.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            i += 1; continue
        if text.startswith('--', i):
            eol = text.find('\n', i)
            i = len(text) if eol < 0 else eol + 1
            continue
        if text.startswith(':=', i) and not stack:
            return text[start:i].rstrip()
        c = text[i]
        if c in '([{⟨': stack.append(c)
        elif c in closing:
            assert stack and stack.pop() == closing[c], (name, i, c)
        i += 1
    raise ValueError('No top-level theorem body: ' + name)


def header(module, original, target, context):
    text = (ROOT / 'YoungMixtures' / (module + '.lean')).read_text()
    name = original.rsplit('.', 1)[-1]
    sig = extract_signature(text, name)
    return 'theorem ' + target + (' ' + context if context else '') + sig

def generated():
    defs = (ROOT / 'YoungMixtures/Defs.lean').read_text()
    johnson_defs = (ROOT / 'YoungMixtures/JohnsonDefs.lean').read_text()
    johnson_defs = johnson_defs.replace('import YoungMixtures.Defs\n', '', 1)
    common = '\nnamespace YoungMixturesChallenge\n\nopen YoungMixtures\nopen YoungMixtures.Johnson\nopen scoped BigOperators Classical\n\n'
    challenge = ('/-! Generated independent mathematical definitions and intentional target holes.\n'
                 'Do not import Solution. -/\n' + defs + '\n' + johnson_defs + common)
    solution = ('import YoungMixtures.Affine\nimport YoungMixtures.JohnsonPositive\nimport YoungMixtures.JohnsonAutomorphisms\n\n/-! Generated source proofs with identical target signatures.\n'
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
    audit = 'import YoungMixtures.JohnsonPositive\nimport YoungMixtures.JohnsonAutomorphisms\nimport YoungMixtures.Solution\n\n'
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
