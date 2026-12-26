#!/usr/bin/env python3
"""Generate independent theorem signatures and the kernel audit target list."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Splits', 'central_split_family', "r p h hr"),
    ('Packing', 'report_packing', "r p h hr rho hρ hρ' hm report hreport"),
    ('Channels', 'cfn_entropy_contraction', "theta ht ht'"),
    ('Common', 'common_leaf_law', "pi P eta hP hη hcontract r p h hr"),
    ('Packing', 'hard_family_parameters', "rho hρ hρ'"),
    ('Lower', 'polynomial_recall_lower', "pi P eta rho hP hη hη' hπ hcontract hρ hρ' r p h length hr hlarge hm hk E"),
    ('Channels', 'equal_input_contraction', "pi hpi hpos theta ht ht'"),
    ('Marker', 'marker_score_bounds', "r p h theta ht ht' j bits"),
    ('Anchor', 'anchored_recovery', "r p h length hr theta delta ht ht' hδ hδ' hk"),
    ('Ball', 'split_ball_count', "n b hn hb anchor report hreport"),
    ('Representation', 'leafLaw_eq_graph', "pi P bits y"),
    ('Common', 'common_leaf_law_stem', "pi P eta hP hη hcontract r p h"),
    ('Lower', 'polynomial_recall_stem', "pi P eta rho hP hη hη' hcontract hρ hρ' r p h length hr hlarge hm hk E"),
    ('Critical', 'cfn_entropy_remainder', "theta ht ht' w hw"),
    ('Critical', 'cfn_block_information', "theta ht ht' h"),
    ('Critical', 'cfn_recall_lower', "theta rho ht ht' hρ hρ' r p h length hr hlarge hm hk E"),
    ('Critical', 'critical_recall_lower', "theta rho ht critical hρ hρ' r p h length hr hlarge hm hk E"),
    ('Marker', 'marker_score_exact', "r p h theta ht ht' j bits"),
    ('Anchor', 'anchored_recovery_exact', "r p h length hr theta delta ht ht' hδ hk"),
    ('Critical', 'critical_recovery', "r p h length hr theta delta ht critical hδ hk"),
    ('Ball', 'split_ball_choose', "n b hn hb anchor report hreport"),
    ('Count', 'finite_report_bound', "n b hn hb a law valid kernel random report budget"),
]


def generate():
    library = ROOT/'SplitRecall'
    palomar = ROOT/'palomar/SplitRecall'
    shared = '\nnamespace SplitRecallChallenge\n\nopen SplitRecall\n\n'
    challenge = 'module\n\npublic import SplitRecall.Defs\n\nopen scoped Classical\n\npublic section\n'+shared
    solution = 'module\n\npublic import SplitRecall.Main\n\nopen scoped Classical\n\npublic section\n'+shared
    names = []
    for module, name, args in TARGETS:
        text = (library/f'{module}.lean').read_text()
        signature = re.search(r'^theorem '+name+r'\b[\s\S]*? := by\n', text, re.M).group(0)
        signature = signature.replace('(_h', '(h')
        challenge += signature+'  sorry\n\n'
        solution += signature+f'  exact SplitRecallResult.{name}' + (f' {args}' if args else '') + '\n\n'
        names.append('SplitRecallChallenge.'+name)
    assert len(names) == len(set(names))
    end = 'end SplitRecallChallenge\n'
    config = {'challenge_module': 'SplitRecall.Challenge',
              'solution_module': 'SplitRecall.Solution',
              'theorem_names': names, 'definition_names': [],
              'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'], 'enable_nanoda': True}
    modules = [f.stem for f in sorted(library.glob('*.lean'))]+['Solution']
    imports = ''.join('import all SplitRecall.'+m+'\n' for m in modules)
    audit = ROOT/'scripts/Audit.lean'
    body = re.sub(r'(import all SplitRecall\.\w+\n)+', imports, audit.read_text())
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
