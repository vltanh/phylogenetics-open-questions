#!/usr/bin/env python3
"""Source-only checks; this script does not run Lean or certify elaboration."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
package = root / "palomar" / "PolytomyLoss"

def without_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1; i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1; i += 2
        elif depth:
            i += 1
        elif text.startswith('--', i):
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i]); i += 1
    assert depth == 0
    return ''.join(out)

def headers(path):
    text = without_comments(path.read_text())
    return {m.group(1): ' '.join(m.group(0).split())
            for m in re.finditer(r'(?m)^theorem\s+(\w+)\b[\s\S]*?:=\s*by', text)}

challenge = headers(package / 'Challenge.lean')
solution = headers(package / 'Solution.lean')
assert challenge == solution, 'Challenge/Solution signatures differ'
config = json.loads((package / 'comparator.json').read_text())
assert set(config['theorem_names']) == {'PolytomyLossChallenge.' + name for name in challenge}
assert set(re.findall(r'^import (.+)$', (package / 'Challenge.lean').read_text(), re.M)) == {'PolytomyLoss.Defs'}
proofs = list((root / 'PolytomyLoss').glob('*.lean')) + [package / 'Solution.lean']
for path in proofs:
    text = without_comments(path.read_text())
    assert not re.search(r'\b(?:sorry|admit|axiom|sorryAx|native_decide)\b', text), path
    assert not re.search(r'\bunsafe\s+(?:def|theorem)', text), path
assert len(re.findall(r'\bsorry\b', without_comments((package / 'Challenge.lean').read_text()))) == len(challenge)
print(json.dumps({'proof_sources_scanned': len(proofs), 'matching_challenge_targets': len(challenge),
                  'proof_holes_outside_challenge': 0, 'lean_compilation': 'not run', 'result': 'PASS'}, indent=2))
