"""Stream a simulated instance to the estimator, then compare internal splits."""

import json
import re
import subprocess
import sys
import time
from pathlib import Path
from tempfile import TemporaryFile


def splits(text, labels):
    taxa = frozenset(labels)
    groups = set()
    stack = []
    seen = set()
    tokens = re.findall(r't[0-9]+|[(),;]', text)
    assert ''.join(tokens) == text.strip()
    for token in tokens:
        if token == '(':
            stack.append([])
        elif token.startswith('t'):
            v = int(token[1:])
            assert v not in seen and v in taxa
            seen.add(v)
            stack[-1].append(frozenset({v}))
        elif token == ')':
            children = stack.pop()
            assert len(children) == (2 if stack else 3)
            group = frozenset().union(*children)
            if stack:
                groups.add(group if 0 in group else taxa-group)
                stack[-1].append(group)
    assert seen == taxa and len(groups) == len(labels)-3 and not stack
    return groups


def ground_truth(labels):
    taxa = frozenset(labels)
    tree = set()
    parts = [frozenset({v}) for v in labels]
    while len(parts) > 2:
        parts = [a | b for a, b in zip(parts[::2], parts[1::2], strict=True)]
        tree.update(p if 0 in p else taxa-p for p in parts)
    assert len(tree) == len(labels)-3
    return tree


def run(folder, height, size, seed, deletion, insertion, flip):
    args = [height, size, seed, deletion, insertion, flip]
    start = time.monotonic()
    with TemporaryFile(dir=folder) as events:
        with subprocess.Popen([folder/'simulate', *map(str, args)], stdout=subprocess.PIPE,
                              stderr=events) as sim:
            out = subprocess.run([folder/'relative'], stdin=sim.stdout,
                                 capture_output=True, check=True)
            sim.stdout.close()
            assert sim.wait() == 0
        elapsed = time.monotonic() - start
        events.seek(0)
        tips, counts = events.read().decode().splitlines()
    labels = list(map(int, tips.split()[1:]))
    tree = splits(out.stdout.decode(), labels)
    real = ground_truth(labels)
    meta = (counts + ' ' + out.stderr.decode()).split()
    return dict(height=height, length=size, seed=seed, deletion=deletion,
                insertion=insertion, flip=flip, **dict(zip(meta[::2], map(int, meta[1::2]))),
                recovered=len(tree & real), target=len(real),
                seconds=round(elapsed, 3))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions to check the output tree.')
    print(json.dumps(run(Path(sys.argv[1]).resolve(), *map(int, sys.argv[2:]))))
