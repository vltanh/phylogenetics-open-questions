#!/usr/bin/env python3
"""Produce independent Mathlib-only Challenge/Solution files and audit sources.

No compiler or kernel check is performed here. The Challenge replaces every
theorem proof with an intentional target hole; the Solution retains every proof.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ['Defs', 'Connectivity', 'Exterior', 'Literal']
TARGETS = [
    'local_taxa', 'reach_valid_iff', 'transfer_left', 'swap_top_left',
    'side_perm', 'packed_perm', 'flatten_core', 'core_connected_iff',
    'Tree.iso_taxa', 'Network.connected_iff',
    'Network.connected_preserves_taxa', 'Network.signature_test_correct',
    'Literal.head_target_exhaustion', 'Literal.reuse_injective',
    'Literal.reuse_range', 'Literal.literal_rewire_eq',
    'Literal.Rooted.root_reaches',
    'Literal.Port.split_from_neighborhood', 'Literal.Port.swap_from_neighborhood',
    'Literal.Port.split_degrees', 'Literal.Port.swap_degrees',
    'Literal.Port.split_exterior', 'Literal.Port.swap_exterior',
]
DECL = re.compile(r'^(?:@\[[^\n]*\]\s*)?(?:private\s+)?theorem\s+(\w+)', re.M)
NEXT = re.compile(r'^(?:/--|/-!|@\[|(?:(?:private|noncomputable)\s+)?(?:theorem|lemma|def|abbrev|inductive|structure|namespace|end|instance)\b)', re.M)


def proof_ranges(source):
    ranges = []
    for m in DECL.finditer(source):
        assignment = source.find(':=', m.end())
        assert assignment >= 0, m.group(1)
        following = NEXT.search(source, assignment + 2)
        end = following.start() if following else len(source)
        ranges.append((m.group(1), m.start(), assignment, end))
    return ranges


def generated():
    pieces = ['import Mathlib\n']
    for name in MODULES:
        source = (ROOT / 'HeadComponents' / (name + '.lean')).read_text()
        source = re.sub(r'^import [^\n]+\n', '', source, flags=re.M)
        pieces.append(source.replace('HeadComponents', 'HeadComponentsChallenge'))
    solution = '\n'.join(pieces)
    challenge = solution
    for _, _, assignment, end in reversed(proof_ranges(solution)):
        challenge = challenge[:assignment] + ':= by\n  sorry\n\n' + challenge[end:]
    return challenge, solution


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    challenge, solution = generated()
    dest = ROOT / 'palomar' / 'HeadComponents'
    for name, content in [('Challenge.lean', challenge), ('Solution.lean', solution)]:
        path = dest / name
        if args.check:
            assert path.read_text() == content, f'{name} is stale'
        else:
            path.write_text(content)
    config = {
        'challenge_module': 'HeadComponents.Challenge',
        'solution_module': 'HeadComponents.Solution',
        'theorem_names': ['HeadComponentsChallenge.' + n for n in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    config_text = json.dumps(config, indent=2) + '\n'
    path = dest / 'comparator.json'
    if args.check:
        assert path.read_text() == config_text, 'comparator.json is stale'
    else:
        path.write_text(config_text)
    forbidden = re.compile(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s', re.M)
    assert not forbidden.search(solution), 'admission or extra axiom in Solution'
    sr = proof_ranges(solution); cr = proof_ranges(challenge)
    assert len(sr) == len(cr)
    for (sn, ss, sa, _), (cn, cs, ca, _) in zip(sr, cr):
        assert sn == cn and solution[ss:sa] == challenge[cs:ca], sn
    # Everything except theorem proof bodies is literally identical.
    def strip_proofs(s):
        for _, _, assignment, end in reversed(proof_ranges(s)):
            s = s[:assignment] + ':= PROOF\n\n' + s[end:]
        return s
    assert strip_proofs(solution) == strip_proofs(challenge)
    print(json.dumps({'matching_targets': len(TARGETS),
                      'theorem_headers': len(sr),
                      'challenge_holes': len(re.findall(r'\bsorry\b', challenge)),
                      'solution_holes': 0,
                      'compiled': False}, indent=2))


if __name__ == '__main__':
    main()
