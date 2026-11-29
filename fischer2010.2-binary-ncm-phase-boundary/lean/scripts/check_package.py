#!/usr/bin/env python3
"""Source-only package checks. This does not elaborate Lean or verify proofs."""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TARGETS = json.loads((ROOT/'scripts/targets.json').read_text())
CHALLENGE = ROOT/'palomar/BinaryPhase/Challenge.lean'
SOLUTION = ROOT/'palomar/BinaryPhase/Solution.lean'


def statement(text, name):
    found = re.search(r'(?m)^theorem '+re.escape(name)+r'\b[\s\S]*? := by', text)
    assert found, f'Missing theorem: {name}'
    return found.group(0)


def without_comments(text):
    # Lean block comments nest. String contents are irrelevant in these modules.
    out = []
    i = depth = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, 'Unclosed Lean comment'
    return ''.join(out)


def main():
    challenge, solution = CHALLENGE.read_text(), SOLUTION.read_text()
    imports = re.findall(r'(?m)^import\s+(.+)$', challenge)
    assert imports == ['Mathlib'], 'Challenge must not import this project'
    defs = (ROOT/'BinaryPhase/Defs.lean').read_text()
    start, end = '-- BEGIN SHARED DEFINITIONS\n', '-- END SHARED DEFINITIONS\n'
    extract = lambda s: s.split(start, 1)[1].split(end, 1)[0]
    assert extract(defs) == extract(challenge), 'Shared definitions differ'
    for target in TARGETS:
        name = target['name']
        lib = (ROOT/f"BinaryPhase/{target['module']}.lean").read_text()
        assert statement(lib, name) == statement(challenge, name) == statement(solution, name), name
    config = json.loads((ROOT/'palomar/BinaryPhase/comparator.json').read_text())
    assert config['theorem_names'] == ['BinaryPhaseChallenge.'+t['name'] for t in TARGETS]
    for path in ROOT.rglob('*.lean'):
        if '.lake' in path.parts or path == CHALLENGE:
            continue
        text = without_comments(path.read_text())
        assert not re.search(r'\b(sorry|admit|axiom)\b', text), path
    assert len(re.findall(r'\bsorry\b', without_comments(challenge))) == len(TARGETS)
    manifest = json.loads((ROOT/'lake-manifest.json').read_text())
    assert manifest['name'] == 'BinaryPhase'
    mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
    assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    print(f'Passed source-only checks for {len(TARGETS)} exact signatures and shared definitions.')
    print('No Lean compilation, kernel verification, axiom audit, or Comparator execution was performed.')


if __name__ == '__main__':
    main()
