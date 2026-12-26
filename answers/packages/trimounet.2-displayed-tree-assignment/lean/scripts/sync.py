#!/usr/bin/env python3
"""Generate independent theorem signatures and the kernel audit target list."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Markers', 'optimum_exists', 'fixed loss'),
    ('Markers', 'all_optima_are_products', 'fixed loss z'),
    ('Markers', 'forcing_one_choice', 'fixed loss b x'),
    ('Markers', 'intersection_union_size', 'μ A C α h'),
    ('Markers', 'single_switch', 'r stable localEdge hw'),
    ('Markers', 'marker_sum', 'a loss z'),
    ('Global', 'local_regret', 'exactLoss approxLoss ε herror z y hmin'),
    ('Global', 'global_exists', 'fit'),
    ('Global', 'global_iff', 'fit d s'),
    ('Law', 'ordered_mass', 'n row ht hc'),
    ('Law', 'alignment_total', 'v n row ht hc report'),
    ('Grid', 'positive_grid', 'm hm p hn ht'),
    ('Grid', 'alignment_bound', 'allowed p q r hr hp hq'),
    ('Grid', 'alignment_grid', 'm hm allowed row state p hn ht'),
    ('Grid', 'profile_gap', 'r best target n hr ht h'),
    ('Risk', 'fit_size', 'P hn ht p c ρ hc h hproxy reject hr'),
    ('Law', 'simultaneous', 'p hp bad error he α hs'),
    ('Risk', 'fit_power', 'P hn p hp c ρ hc hρ h hproxy bad miss hm'),
    ('Risk', 'best_kept', 'P c hc x h hp hb'),
    ('Risk', 'columns_total', 'p ht n'),
    ('Risk', 'affinity_columns', 'p q hp hq n'),
    ('Risk', 'affinity_strict', 'p q hp hq ht hu hne'),
    ('Consistency', 'recovery_bound', 'P hn c hc h bad n miss hm'),
    ('Consistency', 'recovery_limit', 'P hn ht c hc h bad hsep miss hm'),
    ('Triplet', 'gains', 'p residual ht'),
    ('Triplet', 'fair_control', 'm p q α hp hpq ha'),
    ('Triplet', 'triple_size', 'n p q r α hp hpq hr ht ha'),
    ('Risk', 'decision_floor', 'p q d'),
    ('Robust', 'score_edits', 'X Y hx hy he'),
    ('Robust', 'robust_guides', 'hn μ X hx hi hr g hg t Y hy d r hd hr\''),
    ('Law', 'varying_reports', 'v n row ht hc report'),
]


def generate():
    library = ROOT/'DisplayedAssignment'
    palomar = ROOT/'palomar/DisplayedAssignment'
    shared = '\nnamespace DisplayedAssignmentChallenge\n\nopen DisplayedAssignment Filter Topology Finset MeasureTheory ProbabilityTheory\n\n'
    challenge = 'module\n\npublic import DisplayedAssignment.TripletDefs\n\nopen scoped Classical\n\npublic section\n'+shared
    solution = 'module\n\npublic import DisplayedAssignment\n\nopen scoped Classical\n\npublic section\n'+shared
    names = []
    for module, name, args in TARGETS:
        text = (library/f'{module}.lean').read_text()
        signature = re.search(r'^theorem '+name+r'\b[\s\S]*? := by\n', text, re.M).group(0)
        challenge += signature+'  sorry\n\n'
        solution += signature+f'  exact DisplayedAssignment.{name}' + (f' {args}' if args else '') + '\n\n'
        names.append('DisplayedAssignmentChallenge.'+name)
    assert len(names) == len(set(names))
    end = 'end DisplayedAssignmentChallenge\n'
    config = {'challenge_module': 'DisplayedAssignment.Challenge',
              'solution_module': 'DisplayedAssignment.Solution',
              'theorem_names': names, 'definition_names': [],
              'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'], 'enable_nanoda': True}
    modules = [f.stem for f in sorted(library.glob('*.lean'))]+['Solution']
    imports = 'import all DisplayedAssignment\n'+''.join('import all DisplayedAssignment.'+m+'\n' for m in modules)
    audit = ROOT/'scripts/Audit.lean'
    body = re.sub(r'(import all DisplayedAssignment(?:\.\w+)?\n)+', imports, audit.read_text())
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
