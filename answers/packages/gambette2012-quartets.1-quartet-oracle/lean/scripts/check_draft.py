#!/usr/bin/env python3
"""Textual draft audit only: deliberately does not invoke Lean or Comparator."""

from pathlib import Path
import json
import re


ROOT = Path(__file__).resolve().parents[1]


def uncomment(text):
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
    assert depth == 0, 'Unclosed block comment.'
    return ''.join(out)


def headers(text):
    clean = uncomment(text)
    ans = {}
    for m in re.finditer(r'\btheorem\s+(\w+)(.*?)\s*:=\s*by', clean, re.S):
        assert m[1] not in ans, 'Duplicate theorem name.'
        ans[m[1]] = ' '.join(m[2].split())
    return ans


def main():
    challenge = ROOT / 'palomar/QuartetOracle/Challenge.lean'
    solution = ROOT / 'palomar/QuartetOracle/Solution.lean'
    c = headers(challenge.read_text())
    s = headers(solution.read_text())
    assert c == s, 'Challenge/Solution statement headers differ.'
    assert len(c) == 15
    imports = re.findall(r'^import\s+(.+)$', uncomment(challenge.read_text()), re.M)
    assert imports == ['QuartetOracle.Defs'], 'Challenge imports proof-bearing modules.'
    defs = uncomment((ROOT / 'QuartetOracle/Defs.lean').read_text())
    assert not re.search(r'\b(theorem|lemma|axiom|sorry|admit)\b', defs)
    assert re.findall(r'^import\s+(.+)$', defs, re.M) == ['Mathlib']
    files = list((ROOT / 'QuartetOracle').glob('*.lean')) + [solution]
    bad = re.compile(r'\b(sorry|admit|axiom|sorryAx|native_decide|unsafe)\b')
    for path in files:
        assert not bad.search(uncomment(path.read_text())), str(path)
    config = json.loads((ROOT / 'palomar/QuartetOracle/comparator.json').read_text())
    assert config['theorem_names'] == ['QuartetOracleChallenge.' + name for name in c]
    assert config['enable_nanoda'] is True
    assert set(config['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
    holes = len(re.findall(r'\bsorry\b', uncomment(challenge.read_text())))
    assert holes == len(c)
    toolchain = (ROOT / 'lean-toolchain').read_text().strip()
    assert toolchain == 'leanprover/lean4:v4.37.0-rc1'
    print(json.dumps({'status': 'passed', 'kind': 'textual source audit',
                      'matching_targets': len(c), 'intentional_challenge_holes': holes,
                      'proved_source_files_scanned': len(files),
                      'lean_compilation': 'not run', 'kernel_check': 'not run',
                      'nanoda': 'not run', 'comparator': 'not run'}, indent=2))


if __name__ == '__main__':
    main()
