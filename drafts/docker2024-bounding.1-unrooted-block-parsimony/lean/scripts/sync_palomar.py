#!/usr/bin/env python3
"""Generate theorem-free independent Challenge definitions and matching targets.

--check performs a source equality check only, not Lean elaboration or axiom
analysis. Solution proof bodies are explicit calls to the library declarations.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Paths', 'exists_path', 'walk_loop_erasure', 'BlockParsimony.Walk.exists_path p'),
    ('Paths', 'edge_connected_in_piece', None, 'BlockParsimony.edge_connected_in_piece hspan hcycle e'),
    ('Paths', 'lift_piece_walk', None, 'BlockParsimony.lift_piece_walk hspan hcycle p b hp'),
    ('Paths', 'zero_piece_transfer', None, 'BlockParsimony.zero_piece_transfer hspan hcycle x b hzero'),
    ('Counting', 'local_exchange_bound', None, 'BlockParsimony.local_exchange_bound x b'),
    ('Counting', 'piecewise_ratio', None, 'BlockParsimony.piecewise_ratio hspan hcycle x budget hbudget'),
    ('Counting', 'coloring_ratio', None, 'BlockParsimony.coloring_ratio hspan hcycle x k hbudget'),
    ('Counting', 'complement_card', None, 'BlockParsimony.complement_card label S b'),
    ('Minima', 'soft_interval', None, 'BlockParsimony.soft_interval N family T hT label hspan hcycle allowed k hbudget'),
    ('Minima', 'alignment_ratio', None, 'BlockParsimony.alignment_ratio N family T label hspan hcycle allowed weight k hbudget'),
    ('Minima', 'independent_le_common', None, 'BlockParsimony.independent_le_common N family allowed weight'),
    ('Minima', 'common_alignment_ratio', None, 'BlockParsimony.common_alignment_ratio N family T label hspan hcycle allowed weight k hbudget'),
    ('GraphBridge', 'spanning_tree_complement_card', None, 'BlockParsimony.spanning_tree_complement_card G S hsub htree'),
    ('GraphBridge', 'graph_exchange_budget', None, 'BlockParsimony.graph_exchange_budget G S T hS hT htree k hrank'),
    ('GraphBridge', 'certified_block_soft_ratio', None, 'BlockParsimony.certified_block_soft_ratio N family T label vertices hspan hcycle htrees allowed k hrank'),
    ('GraphBridge', 'switching_piece_budget', None, 'BlockParsimony.switching_piece_budget N root S T hS hT label b'),
    ('GraphBridge', 'switching_soft_ratio', None, 'BlockParsimony.switching_soft_ratio N root family T hT label hspan hcycle hchoices allowed k hk'),
    ('Sharpness', 'fan_good_spans', None, 'BlockParsimony.fan_good_spans i₀'),
    ('Sharpness', 'fan_bad_spans', None, 'BlockParsimony.fan_bad_spans i₀'),
    ('Sharpness', 'fan_exact_scores', None, 'BlockParsimony.fan_exact_scores i₀'),
    ('Sharpness', 'fan_sharp_family', None, 'BlockParsimony.fan_sharp_family i₀ family hspan hgood'),
]


def generate():
    defs = []
    for name in ['Defs', 'SharpDefs']:
        text = (ROOT / 'BlockParsimony' / (name + '.lean')).read_text()
        defs.append(re.sub(r'^import .*\n', '', text, flags=re.M).strip())
    preamble = '''namespace BlockParsimonyChallenge
open BlockParsimony
open scoped BigOperators
variable {V E B C : Type*} [DecidableEq E] [DecidableEq B] [DecidableEq C]
variable {N : Incidence V E} {S T : Finset E} {label : E → B}

'''
    imports = dict.fromkeys(
        line
        for name in ('Defs', 'SharpDefs', 'GraphBridge')
        for line in (ROOT / 'BlockParsimony' / (name + '.lean')).read_text().splitlines()
        if line.startswith('import Mathlib.')
    )
    challenge = '\n'.join(imports) + '\n\n' + '\n\n'.join(defs) + '\n\n' + preamble
    solution = 'import BlockParsimony.Main\n\n' + preamble
    names, audit = [], []
    for module, original, alias, proof in TARGETS:
        source = (ROOT / 'BlockParsimony' / (module + '.lean')).read_text()
        match = re.search(r'^theorem ' + re.escape(original) + r'\b', source, re.M)
        if match is None:
            raise AssertionError(original)
        start, depth, stop = match.start(), 0, None
        for offset in range(start, len(source)):
            ch = source[offset]
            if ch in '([{':
                depth += 1
            elif ch in ')]}':
                depth -= 1
            elif ch == ':' and source[offset:offset+2] == ':=' and depth == 0:
                stop = offset
                break
        if stop is None or depth != 0:
            raise AssertionError('No top-level proof delimiter for ' + original)
        header = source[start:stop].rstrip()
        alias = alias or original
        header = header.replace('theorem ' + original, 'theorem ' + alias, 1)
        challenge += header + ' := by\n  sorry\n\n'
        solution += header + ' := by\n  exact ' + proof + '\n\n'
        names.append('BlockParsimonyChallenge.' + alias)
        lib = ('BlockParsimony.Walk.' if original == 'exists_path' else 'BlockParsimony.') + original
        audit.append('#print axioms ' + lib)
    challenge += 'end BlockParsimonyChallenge\n'
    solution += 'end BlockParsimonyChallenge\n'
    config = dict(challenge_module='BlockParsimony.Challenge',
                  solution_module='BlockParsimony.Solution', theorem_names=names,
                  definition_names=[], permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'],
                  enable_nanoda=True)
    return {'palomar/BlockParsimony/Challenge.lean': challenge,
            'palomar/BlockParsimony/Solution.lean': solution,
            'palomar/BlockParsimony/comparator.json': json.dumps(config, indent=2) + '\n',
            'scripts/Audit.lean': 'import BlockParsimony.Main\n\n' + '\n'.join(audit) + '\n'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    generated = generate()
    for name, contents in generated.items():
        path = ROOT / name
        if args.check:
            assert path.read_text() == contents, f'Stale generated file: {name}'
        else:
            path.write_text(contents)
    print(f'{len(TARGETS)} matching Challenge/Solution targets; definition copies aligned')
