#!/usr/bin/env python3
"""Generate independent theorem signatures and the kernel audit target list."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Lift', 'exact_elimination', "N hN integer c"),
    ('Optimum', 'half_integral_optimum', "N hN"),
    ('Optimum', 'additive_bound', "N hN f l i hF hL hI"),
    ('Sharp', 'one_hybrid_sharp', ""),
    ('Average', 'average_transfer', "prior draw height good i l a n r hn hr hh hBad hRec hScore"),
    ('Main', 'native_minima', "N hN"),
    ('Fitch', 'relaxed_tree_bound', "t z c h"),
    ('Fitch', 'trace_fitch', "t x c h"),
    ('Trial', 'valid_count', "n r m a hn hr hm ha"),
    ('Trial', 'retry_weight', "total accepted tries ht ha hle"),
    ('Trial', 'pair_probability', "q hq"),
    ('Reciprocal', 'reciprocal_law', "P X k p hp hx"),
    ('Reciprocal', 'paired_bound', "P X k p n cap i e hp hp' hn hcap hk hx hs"),
    ('Process', 'sparse_average', "K n H p a b P score err d s hn hh hp hp' ha hb hK hs h"),
    ('Survival', 'acceptance_probability', "n hn"),
    ('Height', 'height_moment', "n hn"),
    ('Height', 'accepted_height', "n B hn hB"),
    ('Trial', 'experiment_transfer', "n B hn hB c d hd risk h"),
    ('Fringe', 'fork_test', "l r a b ha hb ha' hb'"),
    ('Fringe', 'sibling_bound', "t P hq h"),
    ('Fringe', 'sibling_product', "d T P hq h"),
    ('Expected', 'expected_pairing', "P X k p n i e hp hp' hn hk hx hs"),
    ('Expected', 'expected_average', "K n H p a b P score err d s hn hh hp hp' ha hb hK hs h₁ h₂"),
    ('Touch', 'first_hit', "n m s a u hn hm hs ha hu"),
    ('Touch', 'stopped_transfer', "K n H a b c early rate f touch late d start hn hb hc hK hs ht hl hcap hcost hcharge hlate"),
    ('Touch', 'cohort_size', "P n i j size hi hin hj hm he"),
    ('Touch', 'harmonic_transfer', "P n r a b c risk mass late hn hr hb hc hm hf"),
    ('Touch', 'sublinear_rate', "P n a b c r K H f touch late mass cohorts hn hb hc hm hK h₀ hcap hcost hcharge hlate"),
]


def generate():
    library = ROOT/'SparsePPS'
    palomar = ROOT/'palomar/SparsePPS'
    shared = '\nnamespace SparsePPSChallenge\n\nopen SparsePPS Finset\n\n'
    challenge = 'module\n\npublic import SparsePPS.FringeDefs\n\nopen scoped Classical\n\npublic section\n'+shared
    solution = 'module\n\npublic import SparsePPS\n\nopen scoped Classical\n\npublic section\n'+shared
    names = []
    for module, name, args in TARGETS:
        text = (library/f'{module}.lean').read_text()
        signature = re.search(r'^theorem '+name+r'\b[\s\S]*? := by\n', text, re.M).group(0)
        challenge += signature+'  sorry\n\n'
        solution += signature+f'  exact SparsePPS.{name}' + (f' {args}' if args else '') + '\n\n'
        names.append('SparsePPSChallenge.'+name)
    assert len(names) == len(set(names))
    end = 'end SparsePPSChallenge\n'
    config = {'challenge_module': 'SparsePPS.Challenge',
              'solution_module': 'SparsePPS.Solution',
              'theorem_names': names, 'definition_names': [],
              'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'], 'enable_nanoda': True}
    modules = [f.stem for f in sorted(library.glob('*.lean'))]+['Solution']
    imports = 'import all SparsePPS\n'+''.join('import all SparsePPS.'+m+'\n' for m in modules)
    audit = ROOT/'scripts/Audit.lean'
    body = re.sub(r'(import all SparsePPS(?:\.\w+)?\n)+', imports, audit.read_text())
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
