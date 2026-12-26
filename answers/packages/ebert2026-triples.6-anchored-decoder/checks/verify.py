#!/usr/bin/env python3
"""Certify exact signatures and decoding on all small binary level-1 networks."""
from functools import cache
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from anchored_decoder import arcs_of, decode, fork, from_arcs, gall


def bipartitions(labels):
    for r in range(1,len(labels)):
        for a in combinations(labels,r):
            yield a, tuple(b for b in labels if b not in a)


@cache
def sequences(labels):
    if not labels:
        return ((),)
    answers = []
    for size in range(1,len(labels)+1):
        for first in combinations(labels,size):
            suffix = tuple(a for a in labels if a not in first)
            for model,other in product(nets(first),sequences(suffix)):
                answers.append((model,*other))
    return tuple(answers)


@cache
def nets(labels):
    if len(labels)==1:
        return (('L',labels[0]),)
    answers = set()
    for a,b in bipartitions(labels):
        if labels[0] in a:
            answers.update(fork(x,y) for x,y in product(nets(a),nets(b)))
        for h in nets(a):
            for side_parts in sequences(b):
                for j in range(len(side_parts)+1):
                    answers.add(gall(side_parts[:j],side_parts[j:],h))
    return tuple(sorted(answers))


def normalize(net):
    if net[0]=='L':
        return net
    if net[0]=='T':
        return fork(normalize(net[1]),normalize(net[2]))
    a,b = (tuple(map(normalize,s)) for s in net[1:3])
    h = normalize(net[3])
    if a and b:
        return gall(a,b,h)
    for part in reversed(a or b):
        h = fork(part,h)
    return h


total = 0
types = []
for n in range(1,6):
    labels = tuple(range(n))
    seen = {}
    for model in nets(labels):
        triples = frozenset(from_arcs(*arcs_of(model)))
        norm = normalize(model)
        assert from_arcs(*arcs_of(norm))==triples
        assert decode(labels,triples)==norm
        if triples in seen:
            assert seen[triples]==norm
        seen[triples]=norm
        total += 1
    types.append((len(nets(labels)),len(seen)))

a,b,c = (('L',i) for i in range(3))
x = gall((), (a,b), c)
y = gall((), (a,c), b)
assert x!=y
assert from_arcs(*arcs_of(x))==from_arcs(*arcs_of(y))=={(1,2,0),(2,1,0)}

# The complete absence of strict comparisons gives a three-tip star, outside
# the binary level-1 class, while every binary shortcut quotient has a witness.
try:
    decode((0,1,2),set())
except ValueError:
    pass
else:
    raise AssertionError('Accepted an all-empty three-tip signature')

print(f'PASS: {total} binary level-1 networks on one to five leaves.')
print('      Total networks and distinct signatures by size:',types)

from separated_decoder import decode_separated


def fingerprint(graph, leaves):
    """Label-invariant vertex and arc table for the tested separated examples."""
    def key(v):
        stack = [v]
        seen = {v}
        for w in stack:
            for child in graph[w]:
                if child not in seen:
                    stack.append(child)
                    seen.add(child)
        return tuple(sorted(leaves[u] for u in seen if u in leaves)), v in reticulations

    parents = [0]*len(graph)
    for children in graph:
        for v in children:
            parents[v] += 1
    reticulations = {i for i,k in enumerate(parents) if k > 1}
    keys = [key(v) for v in range(len(graph))]
    assert len(set(keys)) == len(keys)
    return frozenset(keys), frozenset((keys[u],keys[v]) for u,cs in enumerate(graph) for v in cs)


# Indegree-three gall, with two parents sharing an ancestor below the split.
# That ancestor has two pendant sectors attached directly to it.
# The root also has a second independent gall and an ordinary off-root leaf.
graph = [
    [1,2,3,4,5],  # root
    [6,7,12,13],  # branching inside first gall, with two pendant sectors
    [8,11],      # third terminal parent of first gall
    [9,14],      # left terminal parent of second gall
    [10,14],     # right terminal parent of second gall
    [],          # outside leaf
    [15,11],     # first terminal parent
    [16,11],     # second terminal parent
    [], [], [],   # pendant leaves
    [17],        # first hybrid
    [], [],      # two leaves at the same internal attachment
    [18],        # second hybrid
    [], [], [], []
]
leaves = {i:chr(65+j) for j,i in enumerate((5,8,9,10,12,13,15,16,17,18))}
triples = from_arcs(graph,leaves)
decoded = decode_separated(tuple(leaves.values()),triples)
assert from_arcs(*decoded)==triples
assert fingerprint(*decoded)==fingerprint(graph,leaves)

# Randomize vertex order and label order on that example, then check recovery.
from random import Random
rng = Random(24415)
for _ in range(24):
    order = rng.sample(range(len(graph)),len(graph))
    idx = {u:j for j,u in enumerate(order)}
    rename = dict(zip(leaves, rng.sample(list(leaves.values()), len(leaves)), strict=True))
    moved_graph = [[idx[v] for v in graph[u]] for u in order]
    moved_leaves = {idx[u]:rename[u] for u in leaves}
    triples = from_arcs(moved_graph,moved_leaves)
    decoded = decode_separated(tuple(moved_leaves.values()),triples)
    assert fingerprint(*decoded)==fingerprint(moved_graph,moved_leaves)

# Compare the general decoder with the exact binary shortcut quotients.
count = 0
for n in range(1,5):
    labels = tuple(range(n))
    for model in nets(labels):
        triples = from_arcs(*arcs_of(model))
        decoded = decode_separated(labels,triples)
        assert fingerprint(*decoded)==fingerprint(*arcs_of(normalize(model)))
        count += 1
without_attachment = [[v for v in children if v not in (12,13)] for children in graph]
remaining_vertices = [v for v in range(len(graph)) if v not in (12,13)]
idx = {u:j for j,u in enumerate(remaining_vertices)}
smaller_graph = [[idx[v] for v in without_attachment[u]] for u in remaining_vertices]
smaller_leaves = {idx[u]:label for u,label in leaves.items() if u in idx}
triples = from_arcs(smaller_graph,smaller_leaves)
decoded = decode_separated(tuple(smaller_leaves.values()),triples)
assert fingerprint(*decoded)==fingerprint(smaller_graph,smaller_leaves)

print(f'PASS: general decoder agrees on {count} binary inputs and 26 nonbinary instances.')
