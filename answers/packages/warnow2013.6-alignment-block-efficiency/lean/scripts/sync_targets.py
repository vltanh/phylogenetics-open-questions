#!/usr/bin/env python3
"""Generate independent theorem signatures and the kernel audit target list."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Site', 'exact_site_information', ''),
    ('Site', 'contrast_row_sum', 'i'),
    ('Site', 'exact_gaussian_information', ''),
    ('Main', 'exact_crossover', ''),
    ('Main', 'exact_score_means', 'b hb q _hq'),
    ('Main', 'exact_star_score_variance', 'b hb'),
    ('Main', 'score_efficiency', 'b hb'),
    ('Main', 'crossover_accuracy', 'c κ hc _hκ hPhi'),
    ('Main', 'long_block_approximation', 'B b error C _hC herr hbudget'),
    ('Main', 'finite_marker_beats_global', 'aligned global g hgap ha hg'),
    ('Main', 'phi_strict', ''),
    ('Main', 'compare_limits', 'c κ hc hκ'),
    ('Regret', 'product_regret', 'p q s hp hq h k swap pq qp flip n'),
    ('Regret', 'vanishing_regret', 'A p q s B C hp hq h k swap pq qp flip bounded small'),
]


def generate():
    library = ROOT/'BlockInformation'
    palomar = ROOT/'palomar/BlockInformation'
    shared = '\nnamespace BlockInformationChallenge\n\nopen BlockInformation Filter\n\n'
    challenge = 'module\n\npublic import BlockInformation.Defs\n\npublic section\n'+shared
    solution = 'module\n\npublic import BlockInformation.Main\n\npublic section\n'+shared
    names = []
    for module, name, args in TARGETS:
        text = (library/f'{module}.lean').read_text()
        signature = re.search(r'^theorem '+name+r'\b[\s\S]*? := by\n', text, re.M).group(0)
        challenge += signature+'  sorry\n\n'
        solution += signature+f'  exact BlockInformationProof.{name}{(" "+args) if args else ""}\n\n'
        names.append('BlockInformationChallenge.'+name)
    assert len(names) == len(set(names))
    end = 'end BlockInformationChallenge\n'
    config = {'challenge_module': 'BlockInformation.Challenge',
              'solution_module': 'BlockInformation.Solution',
              'theorem_names': names, 'definition_names': [],
              'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'], 'enable_nanoda': True}
    modules = [f.stem for f in sorted(library.glob('*.lean'))]+['Solution']
    imports = ''.join('import all BlockInformation.'+m+'\n' for m in modules)
    audit = ROOT/'scripts/Audit.lean'
    body = re.sub(r'(import all BlockInformation\.\w+\n)+', imports, audit.read_text())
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
