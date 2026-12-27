#!/usr/bin/env python3
"""Generate independent theorem signatures and the kernel audit target list."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Interval', 'interval_character_average', 'n k length p sign hn hLength hp'),
    ('Design', 'design_isUnit', 'theta hDistinct'),
    ('Design', 'exposure_identifiable', 'L theta hDistinct eta zeta hMoments'),
    ('Stability', 'logarithmic_recovery_bound', 'L theta eta hEta inverse hInv B epsilon floor hB hEpsilon hSmall hFloor observed hClose'),
    ('Action', 'inversion_involutive', 'n s l hs hl X'),
    ('Action', 'order_preserved', 'n s l hs hl X hX'),
    ('Weights', 'event_normalized', 'n L hn eta h p'),
    ('Weights', 'cost_probability', 'n L eta h p'),
    ('Weights', 'cost_order', 'n L eta h g p q'),
    ('Weights', 'best_exists', 'n L hn eta h X Y reach'),
    ('Distance', 'best_symmetric', 'n L hl eta X Y d b'),
    ('Distance', 'best_triangle', 'n L eta X Y Z a b c p q w'),
    ('Distance', 'best_positive', 'n L hn eta h X Y d b'),
    ('Poisson', 'poisson_normalized', 'mu h'),
    ('Poisson', 'edge_mean', 'n L k hn eta heta f hf X'),
    ('Path', 'path_moment', 'n L k hn hl left right X hLeft hRight'),
    ('Gauge', 'reading_invariant', 'n a k s t b c X Y'),
    ('Gauge', 'orientation_good', 'n a X Y v h'),
    ('Projection', 'class_reconstruction', 'n L hn eta'),
    ('Projection', 'total_reconstruction', 'n L hn eta'),
    ('Path', 'path_dft', 'n L hn hl left right X hLeft hRight'),
    ('Perturbation', 'projection_error', 'n L hn eta hEta c hc hFloor z a b ha hAvg hZero'),
    ('Inference', 'estimate_from_readings', 'n L hn eta hEta floor hc hFloor X Y anchor s t revX revY a b ha hb hAvg hZero'),
    ('Jump', 'jump_bound', 'n k s l hs X Y v'),
    ('SecondPath', 'path_variance', 'n L k hn hl left right X hX hLeft hRight'),
    ('Quartets', 'quartet_recovery', 'a b c d t ab ac ad bc bd cd err ht hab hac had hbc hbd hcd'),
    ('Quartets', 'exposure_edge_error', 'a b c d t ab ac bd cd err hab hac hbd hcd'),
    ('Probabilities', 'length_probability_error', 'L K eta estimate hEta err he hEstimate hMass'),
    ('SparseEdits', 'orbit_exists', 'n L hn eta h X Y reach'),
    ('SparseEdits', 'history_arms', 'n L hl X left right'),
    ('SparseReadings', 'isolated_lower', 'n L hp hl X v h g hs r'),
    ('SparseEdits', 'sparse_cost_bound', 'n L hn hp hl pi p hpi C c X v h hs'),
    ('SparsePairs', 'conditional_crowds', 'n L m hn'),
    ('SparseRisk', 'sparse_risk', 'n L hn hp hl pi p hpi C hc c mu hm w d wn ws hd'),
    ('SparseLimit', 'sparse_limit', 'L hp pi p hpi C hc c q hq s hs hdense w d wn ws hd'),
]


def generate():
    library = ROOT/'InversionMoments'
    palomar = ROOT/'palomar/InversionMoments'
    shared = '\nnamespace InversionMomentsChallenge\n\nopen InversionMoments Filter Topology\n\n'
    challenge = 'module\n\npublic import InversionMoments.SparseRiskDefs\npublic import InversionMoments.VarianceDefs\n\nopen scoped Classical\n\npublic section\n'+shared
    solution = 'module\n\npublic import InversionMoments\n\nopen scoped Classical\n\npublic section\n'+shared
    names = []
    for module, name, args in TARGETS:
        text = (library/f'{module}.lean').read_text()
        signature = re.search(r'^theorem '+name+r'\b[\s\S]*? := by\n', text, re.M).group(0)
        challenge += signature+'  sorry\n\n'
        solution += signature+f'  exact InversionMoments.{name}' + (f' {args}' if args else '') + '\n\n'
        names.append('InversionMomentsChallenge.'+name)
    assert len(names) == len(set(names))
    end = 'end InversionMomentsChallenge\n'
    config = {'challenge_module': 'InversionMoments.Challenge',
              'solution_module': 'InversionMoments.Solution',
              'theorem_names': names, 'definition_names': [],
              'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'], 'enable_nanoda': True}
    modules = [f.stem for f in sorted(library.glob('*.lean'))]+['Solution']
    imports = 'import all InversionMoments\n'+''.join('import all InversionMoments.'+m+'\n' for m in modules)
    audit = ROOT/'scripts/Audit.lean'
    body = re.sub(r'(import all InversionMoments(?:\.\w+)?\n)+', imports, audit.read_text())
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
