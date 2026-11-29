#!/usr/bin/env python3
"""Check definition identity and exact target signatures, without running Lean."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
PACKAGE = LEAN / 'palomar' / 'WaldCurvature'


def strip_comments(text):
    text = re.sub(r'/\-[\s\S]*?\-/', '', text)
    return re.sub(r'--[^\n]*', '', text)


def statements(text):
    return {m.group(1): re.sub(r'\s+', ' ', m.group(0).removesuffix(' := by')).strip()
            for m in re.finditer(r'^theorem (\w+)\b[\s\S]*? := by', text, re.M)}


def main():
    definitions = (LEAN / 'WaldCurvature/Defs.lean').read_text()
    challenge = (PACKAGE / 'Challenge.lean').read_text()
    solution = (PACKAGE / 'Solution.lean').read_text()
    assert challenge.startswith(definitions + '\n'), 'Challenge definitions differ'
    assert re.findall(r'^import (\S+)', challenge, re.M) == ['Mathlib']
    config = json.loads((PACKAGE / 'comparator.json').read_text())
    expected = [name.split('.')[-1] for name in config['theorem_names']]
    c, sol = statements(challenge), statements(solution)
    assert list(c) == expected
    assert c == sol, 'Challenge/Solution signature mismatch'
    proofs = {}
    for path in sorted((LEAN / 'WaldCurvature').glob('*.lean')):
        source = path.read_text()
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', strip_comments(source)), path
        proofs.update(statements(source))
    assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', strip_comments(solution))
    assert all(proofs[name] == c[name] for name in c)
    assert len(re.findall(r'\bsorry\b', strip_comments(challenge))) == len(expected)
    report = {'aligned_targets': len(expected), 'copied_definitions_identical': True,
              'proof_holes_or_added_axioms_found': 0, 'lean_compiled': False,
              'kernel_checked': False, 'comparator_run': False}
    print(json.dumps(report, indent=2))
    return report


if __name__ == '__main__':
    main()
