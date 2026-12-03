#!/usr/bin/env python3
"""Synchronize independent definitions and audit all submitted signatures."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
BEGIN = '-- BEGIN SHARED DEFINITIONS'
END = '-- END SHARED DEFINITIONS'


def block(text):
    return text[text.index(BEGIN):text.index(END) + len(END)]


def canonical_tree_name(text):
    # Challenge statements qualify Tree outside the ScotlandNoise namespace.
    return text.replace('ScotlandNoise.Tree', 'Tree')


def signatures(text):
    text = canonical_tree_name(text)
    return {m.group(1): ' '.join(m.group(0).split())
            for m in re.finditer(r'^theorem (\w+)\b[\s\S]*?(?= := by)', text, re.M)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    defs = (ROOT/'ScotlandNoise/Defs.lean').read_text()
    path = ROOT/'palomar/ScotlandNoise/Challenge.lean'
    challenge = path.read_text()
    if not args.check:
        challenge = challenge.replace(block(challenge), block(defs))
        path.write_text(challenge)
    assert canonical_tree_name(block(challenge)) == canonical_tree_name(block(defs)), 'Shared definitions differ'
    solution = (ROOT/'palomar/ScotlandNoise/Solution.lean').read_text()
    production = '\n'.join(p.read_text() for p in (ROOT/'ScotlandNoise').glob('*.lean'))
    c, s, p = map(signatures, (challenge, solution, production))
    targets = json.loads((ROOT/'palomar/ScotlandNoise/comparator.json').read_text())['theorem_names']
    for full in targets:
        name = full.split('.')[-1]
        assert c[name] == s[name] == p[name], 'Statement differs: '+name
    assert set(c) == set(s) == {x.split('.')[-1] for x in targets}
    for path in [*(ROOT/'ScotlandNoise').glob('*.lean'), ROOT/'palomar/ScotlandNoise/Solution.lean']:
        text = re.sub(r'/\-[\s\S]*?\-/', '', path.read_text())
        text = re.sub(r'--[^\n]*', '', text)
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', text), path
    assert challenge.count('  sorry\n') == len(targets)
    print(f'PASS: exact shared definitions; {len(targets)} matching library/Challenge/Solution signatures; no implementation holes')


if __name__ == '__main__':
    main()
