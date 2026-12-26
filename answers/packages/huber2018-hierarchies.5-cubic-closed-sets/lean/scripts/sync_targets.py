#!/usr/bin/env python3
"""Generate/check independent Challenge and Solution from reviewed source files.
This is a source synchronizer, not Lean elaboration or kernel verification.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    'expandOne_compatible_iff', 'closed_expand_iff', 'snFamily_expand',
    'closure_expand', 'valid_expand', 'dense_expand', 'binary_expand',
    'transport_binary_engine', 'agreesOn_insert_of_unqueried',
    'not_closed_insert_star', 'every_crossing_probe', 'crossings_card',
    'crossing_probe_lower_bound', 'dense_hard_family',
]


def rename_namespace(text):
    return text.replace('namespace ClosedSets\n', 'namespace ClosedSetsChallenge\n').replace(
        'end ClosedSets\n', 'end ClosedSetsChallenge\n')


def generated():
    defs = (ROOT/'ClosedSets'/'Defs.lean').read_text()
    proofs = [(ROOT/'ClosedSets'/name).read_text() for name in ('Reduction.lean', 'Adversary.lean')]
    headers = {}
    for proof in proofs:
        for match in re.finditer(r'^theorem\s+(\w+)\b([\s\S]*?)\s*:= by', proof, re.M):
            headers[match.group(1)] = match.group(0)
    assert all(name in headers for name in TARGETS)
    challenge = rename_namespace(defs)
    challenge += '\nnamespace ClosedSetsChallenge\nvariable {α : Type*} [DecidableEq α]\n\n'
    challenge += '\n\n'.join(headers[name] + '\n  sorry' for name in TARGETS)
    challenge += '\n\nend ClosedSetsChallenge\n'
    solution = rename_namespace(defs)
    for proof in proofs:
        solution += '\n' + rename_namespace(re.sub(r'^import [^\n]+\n', '', proof, flags=re.M))
    comparator = {
        'challenge_module': 'ClosedSets.Challenge',
        'solution_module': 'ClosedSets.Solution',
        'theorem_names': ['ClosedSetsChallenge.'+name for name in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    return {'Challenge.lean': challenge, 'Solution.lean': solution,
            'comparator.json': json.dumps(comparator, indent=2)+'\n'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    dest = ROOT/'palomar'/'ClosedSets'
    for name, text in generated().items():
        path = dest/name
        if args.check:
            assert path.read_text() == text, f'stale or inconsistent: {path}'
        else:
            path.write_text(text)
    if args.check:
        for path in (ROOT/'ClosedSets').glob('*.lean'):
            assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', re.sub(r'/\-[\s\S]*?\-/', '', path.read_text())), path
        source = (dest/'Solution.lean').read_text()
        source = re.sub(r'/\-[\s\S]*?\-/', '', source)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', source)
        assert len(re.findall(r'\bsorry\b', (dest/'Challenge.lean').read_text())) == len(TARGETS)
        print(f'Source synchronization passed: {len(TARGETS)} targets; no library/Solution holes.')


if __name__ == '__main__':
    main()
