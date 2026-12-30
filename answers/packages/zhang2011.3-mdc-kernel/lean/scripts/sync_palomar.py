#!/usr/bin/env python3
"""Generate the standalone contract, solution and comparator configuration."""
from pathlib import Path
import argparse
import json
import re

root = Path(__file__).resolve().parents[1]
modules = ['Defs', 'Trees', 'Budget', 'Shape', 'Graft', 'Bellman', 'Main']
texts = []
for module in modules:
    src = (root / 'MdcKernel' / f'{module}.lean').read_text()
    head, body = src.split('@[expose] public section', 1)
    assert head.startswith('module\n') and 'public import' in head
    texts.append(re.sub(r'\bMdcKernel\b', 'MdcKernelChallenge', body.strip()))
prefix = 'module\n\npublic import Mathlib\n\n@[expose] public section\n\n'
solution = prefix + '\n\n'.join(texts) + '\n'
lines = solution.splitlines(keepends=True)
out, names, stack = [], [], []
i = 0
while i < len(lines):
    line = lines[i]
    start = re.match(r'^namespace (\w+)', line)
    end = re.match(r'^end (\w+)', line)
    if start:
        stack.append(start[1])
    if end:
        assert stack.pop() == end[1]
    theorem = re.match(r'^ ?theorem (\w+)', line)
    i += 1
    if not theorem:
        out.append(line)
        continue
    names.append('.'.join(stack + [theorem[1]]))
    while ':= by' not in line:
        out.append(line)
        line = lines[i]
        i += 1
    out.append(line.partition(':= by')[0] + ':= by\n  sorry\n\n')
    while i < len(lines) and not re.match(
            r'^( ?theorem |end |namespace |def |inductive |/--|variable )', lines[i]):
        i += 1
challenge = ''.join(out)
assert not stack and challenge.count('  sorry\n') == len(names)
for pattern in [r'^(?:def|inductive) (\w+)', r'^ ?theorem (\w+)']:
    assert re.findall(pattern, solution, re.M) == re.findall(pattern, challenge, re.M)
config = {
    'challenge_module': 'MdcKernel.Challenge',
    'solution_module': 'MdcKernel.Solution',
    'theorem_names': names, 'definition_names': [],
    'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
    'external_kernels': {'nanoda': ['nanoda_bin'],
                         'con-ron': ['con-ron', '--verified', '--jobs=2']}
}
parser = argparse.ArgumentParser()
parser.add_argument('--check', action='store_true')
args = parser.parse_args()
for name, text in [('Challenge.lean', challenge), ('Solution.lean', solution),
                   ('comparator.json', json.dumps(config, indent=2) + '\n')]:
    path = root / 'palomar' / 'MdcKernel' / name
    if args.check:
        assert path.read_text() == text, name + ' is out of sync'
    else:
        path.write_text(text)
print('Contract, solution and comparator agree with the library.')
