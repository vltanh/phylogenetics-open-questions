"""Directed graph validation and displayed triplets for the constructor CLI."""

from collections import deque
from itertools import combinations, product


def topology(arcs):
    parents = {v: set() for v in arcs}
    for a, children in arcs.items():
        for b in children:
            parents[b].add(a)
    deg = {v: len(p) for v, p in parents.items()}
    todo = deque(v for v in arcs if not deg[v])
    order = []
    while todo:
        v = todo.popleft()
        order.append(v)
        for w in arcs[v]:
            deg[w] -= 1
            if deg[w] == 0:
                todo.append(w)
    assert len(order) == len(arcs), 'not a DAG'
    return parents, order


def triplet(a, b, c):
    return (min(a, b), max(a, b), c)


def displayed(arcs, leaves):
    parents, order = topology(arcs)
    root = order[0]
    retics = [v for v in order if len(parents[v]) > 1]
    answers = set()
    for selected in product(*(parents[v] for v in retics)):
        chosen = dict(zip(retics, selected))
        anc, depth = {root: {root}}, {root: 0}
        for v in order[1:]:
            p = chosen[v] if v in chosen else next(iter(parents[v]))
            anc[v] = anc[p] | {v}
            depth[v] = depth[p] + 1
        
        def lca(a, b):
            return max(anc[leaves[a]] & anc[leaves[b]], key=depth.get)
        
        for a, b, c in combinations(sorted(leaves), 3):
            pairs = [(depth[lca(a,b)], triplet(a,b,c)),
                     (depth[lca(a,c)], triplet(a,c,b)),
                     (depth[lca(b,c)], triplet(b,c,a))]
            pairs.sort(reverse=True)
            assert pairs[0][0] > pairs[1][0]
            answers.add(pairs[0][1])
    return answers
