#!/usr/bin/env python3
"""Generate independent theorem signatures and the kernel audit target list."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Base', 'merge_mass', 'degree hsources hedges hnonempty'),
    ('Base', 'adjacent_interval_endpoint', 'layer antichain target v target_mem upper lower'),
    ('Base', 'guard_budget', 'width assigned'),
    ('Main', 'native_normal_iff_guards', 'width nonempty positive'),
    ('Main', 'normal_sharp', 'width nonempty positive hg'),
    ('Main', 'binary_lower', 'width positive E top degree label u hs'),
    ('Counts', 'binary_balance', 'E root h'),
    ('Packing', 'packing_costs', 'E top s z anti common apart'),
    ('Lower', 'ordinal_lower', 'width positive E top label u hs'),
    ('Lower', 'capped_guards', 'width E top tree label u hs cap hc degree'),
    ('Compact', 'compact_network', 'Q E label h'),
    ('Finite', 'phylo_order', 'Q E label h hg'),
    ('Finite', 'finite_budget', 'Q budget'),
    ('Finite', 'minimum_excess', 'Q E label h'),
    ('Upper', 'block_upper', 'Q E label h s hs'),
    ('Encode', 'cost_entropy', 'F budget h hd'),
    ('Entropy', 'table_realizable', 'A mode'),
    ('Entropy', 'table_lower', 'r budget mode h'),
    ('Extremal', 'support_upper', 'Q E label h s hs hm'),
    ('Extremal', 'support_lower', 'mode s hs'),
    ('Extremal', 'scale_upper', 'Q E label h m hm hM'),
    ('Extremal', 'scale_lower', 'mode m hm'),
]


def generate():
    library = ROOT/'OrdinalLCA'
    palomar = ROOT/'palomar/OrdinalLCA'
    shared = '\nnamespace OrdinalLCAChallenge\n\nopen OrdinalLCA Finset\n\n'
    challenge = 'module\n\npublic import OrdinalLCA.TableDefs\n\nopen scoped Classical\n\npublic section\n'+shared
    solution = 'module\n\npublic import OrdinalLCA\n\nopen scoped Classical\n\npublic section\n'+shared
    names = []
    for module, name, args in TARGETS:
        text = (library/f'{module}.lean').read_text()
        signature = re.search(r'^theorem '+name+r'\b[\s\S]*? := by\n', text, re.M).group(0)
        challenge += signature+'  sorry\n\n'
        solution += signature+f'  exact OrdinalLCA.{name}' + (f' {args}' if args else '') + '\n\n'
        names.append('OrdinalLCAChallenge.'+name)
    assert len(names) == len(set(names))
    end = 'end OrdinalLCAChallenge\n'
    config = {'challenge_module': 'OrdinalLCA.Challenge',
              'solution_module': 'OrdinalLCA.Solution',
              'theorem_names': names, 'definition_names': [],
              'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'], 'enable_nanoda': True}
    modules = [f.stem for f in sorted(library.glob('*.lean'))]+['Solution']
    imports = 'import all OrdinalLCA\n'+''.join('import all OrdinalLCA.'+m+'\n' for m in modules)
    audit = ROOT/'scripts/Audit.lean'
    body = re.sub(r'(import all OrdinalLCA(?:\.\w+)?\n)+', imports, audit.read_text())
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
