#!/usr/bin/env python3
"""Generate or check the independent Palomar definitions and exact theorem signatures."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Cone', 'zeroOptimal_iff', 'r g'),
    ('Cone', 'orthogonal_nuisance_iff', 'r g'),
    ('Blocks', 'grouped_pairDot', 'x y z w u v'),
    ('Blocks', 'residualA_rows', 'x y z w hn i'),
    ('Blocks', 'residualB_rows', 'x y z w hn i'),
    ('Blocks', 'labelled_split_gram', 'x y z w hn'),
    ('Blocks', 'labelled_split_score', 'x y z w hn'),
    ('Blocks', 'crossing_nonpositive_small', 'x y z w hx hy hz hw hn'),
    ('Blocks', 'crossing_positive_iff', 'x y z w hx hy hz hw'),
    ('Blocks', 'crossing_zero_iff', 'x y z w hx hy hz hw'),
    ('Blocks', 'crossing_negative_iff', 'x y z w hx hy hz hw'),
    ('Blocks', 'crossing_positive_all_orders', 'm hm'),
    ('Counterexample', 'split_systems_valid', ''),
    ('Counterexample', 'trees_positive', 'e he'),
    ('Counterexample', 'star_decomposition', 'e p'),
    ('Counterexample', 'candidate_score', 'e'),
    ('Counterexample', 'metric_tree_counterexample', 'e he hsmall p'),
    ('Counterexample', 'improvement_iff', 'e'),
    ('Counterexample', 'rational_witness', ''),
]


def outputs():
    source = (ROOT/'StarLS/Defs.lean').read_text()
    imports = ''.join(line + '\n' for line in source.splitlines() if line.startswith('import Mathlib.'))
    definitions = source.split('-- BEGIN SHARED DEFINITIONS\n')[1]
    definitions = definitions.split('-- END SHARED DEFINITIONS')[0]
    shared_header = '\nnamespace StarLSChallenge\n\nopen StarLS\nopen scoped BigOperators\n'
    shared_header += '\nvariable {ι κ : Type*} [Fintype ι] [Fintype κ]\n\n'
    challenge = imports + '\n-- Deliberate challenge placeholders only.\n'
    challenge += '-- BEGIN SHARED DEFINITIONS\n'+definitions+'-- END SHARED DEFINITIONS\n'+shared_header
    solution = 'import StarLS.Main\n'+shared_header
    audit = 'import StarLS.Main\n\n'
    for module, name, args in TARGETS:
        text = (ROOT/f'StarLS/{module}.lean').read_text()
        match = re.search(r'\btheorem\s+'+re.escape(name)+r'\b([\s\S]*?)\s*:=\s*by\b', text)
        if match is None:
            raise RuntimeError(f'Missing theorem: {name}')
        statement = 'theorem '+name+match.group(1)
        challenge += statement+' := by\n  sorry\n\n'
        solution += statement+' := by\n  exact StarLS.'+name+(' '+args if args else '')+'\n\n'
        audit += '#print axioms StarLS.'+name+'\n'
    challenge += 'end StarLSChallenge\n'
    solution += 'end StarLSChallenge\n'
    comparator = {
        'challenge_module':'StarLS.Challenge',
        'solution_module':'StarLS.Solution',
        'theorem_names':['StarLSChallenge.'+name for _,name,_ in TARGETS],
        'definition_names':[],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],
        'enable_nanoda':True,
    }
    return {
        ROOT/'palomar/StarLS/Challenge.lean':challenge,
        ROOT/'palomar/StarLS/Solution.lean':solution,
        ROOT/'palomar/StarLS/comparator.json':json.dumps(comparator,indent=2)+'\n',
        ROOT/'scripts/Audit.lean':audit,
    }


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    for path, content in outputs().items():
        if args.check:
            if path.read_text()!=content:
                raise SystemExit(f'Submission synchronization failed: {path}')
        else:
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(content)
    print(f'{len(TARGETS)} Challenge/Solution signatures and copied definitions agree.')


if __name__=='__main__':
    main()
