#!/usr/bin/env python3
"""Generate independent theorem signatures and the kernel audit target list."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Passes', 'pass_screen_iff', 'i A feasible'),
    ('Refinement', 'checked_improvement', 'tree mass checked start moves nonedge p'),
    ('Main', 'restriction_has_product_multiplicities', 'tree mass side outside edge feasible fresh'),
    ('Main', 'glue_restrictions', 'tree side p q edge hp hq'),
    ('Recovery', 'local_recovery', 'tree mass binary positive tests'),
    ('Recovery', 'screened_recovery', 'bound screen tree mass binary positive small'),
    ('Converse', 'necessary_screen', 'tree mass size positive correct'),
    ('Converse', 'screen_characterizes_recovery', 'bound'),
    ('Five', 'five_gain', 'tree mass size positive start feasible nonedge'),
    ('Five', 'five_recovery', 'tree mass binary small positive'),
    ('Six', 'six_screen', 'tree size'),
    ('Finite', 'six_bound', ''),
    ('Finite', 'six_recovery', 'tree mass binary positive bound'),
    ('Main', 'caterpillar_pass_escapes', ''),
    ('Count', 'tree_supports', 'tree mass'),
    ('Count', 'arbitrary_supports', 'input m side outside sub fresh prod'),
    ('Reach', 'last_cut_obstruction', 'i m path large weighted'),
    ('Reach', 'pruned_recovery', 'tree binary tests'),
]


def generate():
    library = ROOT/'QfmExact'
    palomar = ROOT/'palomar/QfmExact'
    shared = '\nnamespace QfmExactChallenge\n\nopen QfmExact\n\n'
    challenge = (library/'Defs.lean').read_text().rstrip()+'\n'+shared
    solution = 'module\n\npublic import QfmExact.Main\n\npublic section\n'+shared
    names = []
    for module, name, args in TARGETS:
        text = (library/f'{module}.lean').read_text()
        signature = re.search(r'^theorem '+name+r'\b[\s\S]*? := by\n', text, re.M).group(0)
        challenge += signature+'  sorry\n\n'
        solution += signature+f'  exact QfmExact.{name}' + (f' {args}' if args else '') + '\n\n'
        names.append('QfmExactChallenge.'+name)
    assert len(names) == len(set(names))
    end = 'end QfmExactChallenge\n'
    config = {'challenge_module': 'QfmExact.Challenge',
              'solution_module': 'QfmExact.Solution',
              'theorem_names': names, 'definition_names': [],
              'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'], 'enable_nanoda': True}
    modules = [f.stem for f in sorted(library.glob('*.lean'))]+['Solution']
    imports = ''.join('import all QfmExact.'+m+'\n' for m in modules)
    audit = ROOT/'scripts/Audit.lean'
    body = re.sub(r'(import all QfmExact\.\w+\n)+', imports, audit.read_text())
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
    print('Synchronized definitions, theorem signatures, configuration and audit.')


if __name__ == '__main__':
    main()
