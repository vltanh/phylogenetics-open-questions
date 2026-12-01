#!/usr/bin/env python3
"""Generate/check independent Palomar statements and their exact solution aliases."""
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parents[1]
DECLARATIONS = [
    ('Formulas', 'score_gap_left'),
    ('Formulas', 'score_gap_right'),
    ('Main', 'root_score_unique'),
    ('Main', 'rooted_data_unique'),
    ('Main', 'root_identifiable'),
    ('Main', 'root_score_margin'),
    ('Main', 'central_root_tie'),
    ('Main', 'dataScore_lipschitz'),
    ('Main', 'root_score_robust'),
    ('Main', 'empirical_winner_certified'),
    ('Main', 'margin_sharp_at_boundary'),
]

def statement(module, name):
    text = (ROOT / 'SixTaxonRoot' / (module + '.lean')).read_text()
    begin = text.index('theorem ' + name + ' ')
    end = text.index(' := by', begin)
    return text[begin:end]

def arguments(statement):
    # Every top-level explicit binder precedes the result-type colon.
    i = statement.index(' ')
    depth = 0
    begin = None
    names = []
    for j, char in enumerate(statement):
        if char == '(':
            if depth == 0:
                begin = j + 1
            depth += 1
        elif char == ')':
            depth -= 1
            if depth == 0 and begin is not None:
                binder = statement[begin:j]
                if ':' in binder:
                    names.extend(binder.split(':', 1)[0].split())
        elif char == ':' and depth == 0:
            break
    return ' '.join(names)

def generated():
    defs = (ROOT / 'SixTaxonRoot' / 'Defs.lean').read_text()
    headers = [statement(module, name) for module, name in DECLARATIONS]
    opening = '\nnamespace SixTaxonRootChallenge\n\nopen SixTaxonRoot\n\n'
    challenge = defs + '\n/-! Independent statements. Definitions above are copied verbatim from Defs.lean. -/\n' + opening
    challenge += '\n\n'.join(header + ' := by\n  sorry' for header in headers)
    challenge += '\n\nend SixTaxonRootChallenge\n'
    solution = 'module\n\npublic import SixTaxonRoot.Main\n\n@[expose] public section\n' + opening
    solution += '\n\n'.join(header + ' := by\n  exact SixTaxonRoot.' + name + ' ' + arguments(header)
                            for header, (_, name) in zip(headers, DECLARATIONS))
    solution += '\n\nend SixTaxonRootChallenge\n'
    return {'Challenge.lean': challenge, 'Solution.lean': solution}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    directory = ROOT / 'palomar' / 'SixTaxonRoot'
    directory.mkdir(parents=True, exist_ok=True)
    for filename, content in generated().items():
        path = directory / filename
        if args.check:
            if not path.exists() or path.read_text() != content:
                raise SystemExit(f'Out of sync: {path.relative_to(ROOT)}')
        else:
            path.write_text(content)
    print('Challenge definitions, theorem types, and Solution aliases match the library.')

if __name__ == '__main__':
    main()
