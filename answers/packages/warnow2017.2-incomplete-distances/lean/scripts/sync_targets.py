#!/usr/bin/env python3
"""Generate independent theorem signatures and the kernel audit target list."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Main', 'universalMask', 'taxa a E gap positive'),
    ('Main', 'matchingQuartet', 'T E D _symmetricD gap ε valid small matching accuracy b c d distinct'),
    ('Main', 'matchingSharp', 'taxa a E _matching missing gap positive'),
    ('Main', 'completeSharp', 'taxa a gap positive'),
    ('Main', 'anchorComponents', 'T E D symmetricD gap ε valid small covered accuracy'),
    ('Main', 'anchorHeight', 'T D E gap ε _valid covered accuracy x y distinct obs'),
    ('Main', 'anchorSharp', 'gap positive'),
    ('Main', 'anchorExactWeights', 'T E pos seen'),
    ('Quartet', 'matchingUnique', 'T U E D gap ε v w small matching acc acc\''),
    ('Competitor', 'anchorCompetitor', 'T U E D gap ε valid candidate covered small acc other'),
    ('Main', 'competitorSharp', 'gap positive'),
    ('Competitor', 'anchorCertificate', 'T U F E D gap ε c valid candidate sub covered shift small fit other'),
    ('Main', 'certificateSharp', 'gap positive'),
]


def generate():
    library = ROOT/'IncompleteDistance'
    palomar = ROOT/'palomar/IncompleteDistance'
    shared = '\nnamespace IncompleteDistanceChallenge\n\nopen IncompleteDistance\n\n'
    challenge = (library/'Model.lean').read_text().rstrip()+'\n'+shared
    solution = 'module\n\npublic import IncompleteDistance.Main\n\npublic section\n'+shared
    names = []
    for module, name, args in TARGETS:
        text = (library/f'{module}.lean').read_text()
        signature = re.search(r'^theorem '+name+r'\b[\s\S]*? := by\n', text, re.M).group(0)
        challenge += signature+'  sorry\n\n'
        solution += signature+f'  exact IncompleteDistance.{name} {args}\n\n'
        names.append('IncompleteDistanceChallenge.'+name)
    assert len(names) == len(set(names))
    end = 'end IncompleteDistanceChallenge\n'
    config = {'challenge_module': 'IncompleteDistance.Challenge',
              'solution_module': 'IncompleteDistance.Solution',
              'theorem_names': names, 'definition_names': [],
              'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'], 'enable_nanoda': True}
    modules = [f.stem for f in sorted(library.glob('*.lean'))]+['Solution']
    imports = ''.join('import all IncompleteDistance.'+m+'\n' for m in modules)
    audit = ROOT/'scripts/Audit.lean'
    body = re.sub(r'(import all IncompleteDistance\.\w+\n)+', imports, audit.read_text())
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
