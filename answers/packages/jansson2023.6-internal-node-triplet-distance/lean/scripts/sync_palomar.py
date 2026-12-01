#!/usr/bin/env python3
"""Generate independent Palomar statements and full canonical proof copies.

No Lean process is invoked. The Challenge imports only Mathlib and has exactly
one intentional hole per selected statement. Module-local variable contexts
and all definition bodies are retained verbatim, modulo namespace renaming.
"""
from pathlib import Path
import argparse
import json
import re

LEAN = Path(__file__).resolve().parents[1]
PAL = LEAN / 'palomar/TripletDistance'
MODULES = ['Defs', 'Sparse', 'Compression', 'Weights', 'Main']
TARGETS = {
    'Sparse': [
        'pair2_subset_singleton', 'singleton_cross_zero', 'gamma2_sparse',
        'gamma2_subset_singleton', 'pair2_sparse', 'mixed2_sparse',
        'sparse_counting_transformation'],
    'Compression': [
        'double_zeta_atoms', 'subtree_intersection_from_parents',
        'internal_child_sum', 'loop_charge_product', 'internal_loop_charge',
        'internal_loop_bound'],
    'Weights': ['pair2_ordered', 'weighted_singleton_elision'],
    'Main': ['shared_total_sparse', 'mixed_total_sparse',
             'parametric_sparse', 'all_three_passes_bound'],
}
DECL = re.compile(r'^(?:@\[[^\n]+\]\s+)?theorem\s+(\w+)\b', re.M)


def body(text):
    return re.sub(r'^import[^\n]*\n', '', text, flags=re.M).strip().replace(
        'namespace TripletDistance', 'namespace TripletDistanceChallenge').replace(
        'end TripletDistance', 'end TripletDistanceChallenge')


def statement(text, name):
    match = next(m for m in DECL.finditer(text) if m.group(1) == name)
    start = text.index('theorem ', match.start())
    end = text.index(':=', start)
    return text[start:end].rstrip()


def render():
    sources = {m: body((LEAN / f'TripletDistance/{m}.lean').read_text())
               for m in MODULES}
    solution = 'import Mathlib\n\n' + '\n\n'.join(sources.values()) + '\n'
    challenge = 'import Mathlib\n\n' + sources['Defs'] + '\n'
    for module in MODULES[1:]:
        src = sources[module]
        first = next(DECL.finditer(src))
        # The Main prefix also contains its separately specified total counts.
        prefix = src[:first.start()].rstrip()
        # A preceding declaration docstring is harmless but misleading here.
        prefix = re.sub(r'/--[^/]*-/\s*$', '', prefix, flags=re.S).rstrip()
        selected = '\n\n'.join(statement(src, n) + ' := by\n  sorry'
                                for n in TARGETS[module])
        challenge += '\n' + prefix + '\n\n' + selected + '\n\nend TripletDistanceChallenge\n'
    names = ['TripletDistanceChallenge.' + n
             for module in MODULES[1:] for n in TARGETS[module]]
    config = {
        'challenge_module': 'TripletDistance.Challenge',
        'solution_module': 'TripletDistance.Solution',
        'theorem_names': names,
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    audit = 'import TripletDistance.Main\n\n' + '\n'.join(
        '#print axioms TripletDistance.' + n
        for module in MODULES[1:] for n in TARGETS[module]) + '\n'
    return {
        PAL / 'Challenge.lean': challenge,
        PAL / 'Solution.lean': solution,
        PAL / 'comparator.json': json.dumps(config, indent=2) + '\n',
        LEAN / 'scripts/Audit.lean': audit,
    }


def main(check=False):
    expected = render()
    for path, text in expected.items():
        if check:
            assert path.read_text() == text, f'Stale generated file: {path}'
        else:
            path.write_text(text)
    print(f'Palomar source synchronization: PASS ({sum(map(len, TARGETS.values()))} targets)')


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--check', action='store_true')
    main(p.parse_args().check)
