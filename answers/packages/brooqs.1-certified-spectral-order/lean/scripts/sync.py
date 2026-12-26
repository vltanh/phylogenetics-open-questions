#!/usr/bin/env python3
"""Generate independent theorem signatures and the kernel audit target list."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Rows', 'constant_rows', 'p i'),
    ('Four', 'four_recovery', 'p hp'),
    ('Five', 'reflected_five_recovery', 'a b ha hb'),
    ('Stability', 'stable_order', 'hd F G hF hG plane order δ η e hδ hη he hsep hgap herror hbound'),
    ('Sample', 'sample_order_bound', 'hd hm μ X hX hi F hF hmeans hrange hdiag hmat plane order δ η hδ hη hsep hgap'),
    ('Boundary', 'boundary_nineteen', ''),
    ('Boundary', 'boundary_twenty', ''),
    ('Five', 'binary_replay_population', ''),
    ('Rows', 'symmetric', 'p'),
    ('Four', 'four_margin', 'p hp'),
    ('Five', 'five_recovery', 'p hp'),
    ('Stability', 'stable_centered', 'hd F G hG plane order δ η e hδ hη he hsep hgap herror hbound'),
    ('Stability', 'unique_order', 'hd F σ τ hs ht'),
    ('Boundary', 'nineteen_margin', ''),
    ('Boundary', 'twenty_margin', ''),
    ('Boundary', 'failure_neighborhood', 'G hG herr'),
    ('Boundary', 'twenty_success_bound', 'hm μ X hX hi hmeans hrange hdiag hmat'),
    ('Five', 'five_margin', 'p hp'),
    ('Strong', 'eventual_order', 'hd μ X hX hi F hF hmeans hrange hdiag hmat plane order δ η hδ hη hsep hgap'),
    ('Strong', 'small_consistency', 'hd hle p hp μ X hX hi hmeans hrange hdiag hmat'),
    ('Strong', 'twenty_persistent_failure', 'μ X hX hi hmeans hrange hdiag hmat'),
]


def generate():
    library = ROOT/'CycleSpectral'
    palomar = ROOT/'palomar/CycleSpectral'
    shared = '\nnamespace CycleSpectralChallenge\n\nopen CycleSpectral MeasureTheory ProbabilityTheory\n\n'
    challenge = 'module\n\npublic import CycleSpectral.Defs\n\nopen scoped Classical\n\npublic section\n'+shared
    solution = 'module\n\npublic import CycleSpectral\n\nopen scoped Classical\n\npublic section\n'+shared
    names = []
    for module, name, args in TARGETS:
        text = (library/f'{module}.lean').read_text()
        signature = re.search(r'^theorem '+name+r'\b[\s\S]*? := by\n', text, re.M).group(0).replace('_hF', 'hF')
        challenge += signature+'  sorry\n\n'
        solution += signature+f'  exact CycleSpectral.{name}' + (f' {args}' if args else '') + '\n\n'
        names.append('CycleSpectralChallenge.'+name)
    assert len(names) == len(set(names))
    end = 'end CycleSpectralChallenge\n'
    config = {'challenge_module': 'CycleSpectral.Challenge',
              'solution_module': 'CycleSpectral.Solution',
              'theorem_names': names, 'definition_names': [],
              'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'], 'enable_nanoda': True}
    modules = [f.stem for f in sorted(library.glob('*.lean'))]+['Solution']
    imports = 'import all CycleSpectral\n'+''.join('import all CycleSpectral.'+m+'\n' for m in modules)
    audit = ROOT/'scripts/Audit.lean'
    body = re.sub(r'(import all CycleSpectral(?:\.\w+)?\n)+', imports, audit.read_text())
    body = re.sub(r'let required : List Name := \[.*\]', 'let required : List Name := ['+
                  ', '.join('`'+name for name in names)+']', body)
    return {palomar/'Challenge.lean': challenge+end, palomar/'Solution.lean': solution+end,
            palomar/'comparator.json': json.dumps(config, indent=2)+'\n', audit: body}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for path, text in generate().items():
        if args.check:
            assert path.read_text() == text, f'Out of sync: {path}'
        else:
            path.write_text(text)
    print('Synchronized theorem signatures, configuration and audit.')


if __name__ == '__main__':
    main()
