"""Independent concrete-DAG check of the binet rule used in root-block encodings.

The independent generator is checks/verify.py. This check does not use the
profile relation to recover a binet: it builds arcs, computes dominators,
restricts to the paths from the LSA, and suppresses vertices and duplicate arcs.
"""
from collections import deque
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import networks
from solver import relation_of as rel


def expand(term):
    arcs, leaves = {}, {}

    def vertex():
        v = len(arcs)
        arcs[v] = set()
        return v

    def build(t):
        if t[0] == 'L':
            v = vertex()
            leaves[t[1]] = v
            return v
        r = vertex()
        if t[0] == 'T':
            arcs[r].update((build(t[1]), build(t[2])))
            return r
        h = vertex()
        for side in (t[1], t[2]):
            p = r
            for child in side:
                q = vertex()
                arcs[p].add(q)
                arcs[q].add(build(child))
                p = q
            arcs[p].add(h)
        arcs[h].add(build(t[3]))
        return r

    root = build(term)
    return root, arcs, leaves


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


def restricted_binet(root, arcs, leaves, a, b):
    parents, order = topology(arcs)
    dom = {}
    for v in order:
        dom[v] = {v} if v == root else {v} | set.intersection(*(dom[p] for p in parents[v]))
    common = dom[leaves[a]] & dom[leaves[b]]
    lsa = next(v for v in reversed(order) if v in common)
    descendant = {lsa}
    for v in order:
        if v in descendant:
            descendant.update(arcs[v])
    ancestral = {leaves[a], leaves[b]}
    for v in reversed(order):
        if v in ancestral:
            ancestral.update(parents[v])
    keep = descendant & ancestral
    g = {v: arcs[v] & keep for v in keep}
    while True:
        p, _ = topology(g)
        reducible = next((v for v in g if len(p[v]) == len(g[v]) == 1), None)
        if reducible is None:
            break
        u = next(iter(p[reducible]))
        w = next(iter(g[reducible]))
        g[u].remove(reducible)
        g[u].add(w)  # set edges coalesce any parallel arcs
        del g[reducible]
    p, order2 = topology(g)
    reticulations = [v for v in g if len(p[v]) == 2]
    if not reticulations:
        return None
    assert len(reticulations) == 1
    below = {reticulations[0]}
    for v in order2:
        if v in below:
            below.update(g[v])
    assert (leaves[a] in below) != (leaves[b] in below)
    return (b, a) if leaves[a] in below else (a, b)


def verify(max_n=4):
    totals = []
    for n in range(2, max_n + 1):
        terms = networks(tuple(range(n)))
        observations = 0
        for term in terms:
            root, arcs, leaves = expand(term)
            observed = set()
            for a, b in combinations(range(n), 2):
                binet = restricted_binet(root, arcs, leaves, a, b)
                if binet is not None:
                    observed.add(binet)
                observations += 1
            assert observed == rel(term), (term, observed, rel(term))
        totals.append((n, len(terms), observations))
    return totals


if __name__ == '__main__':
    for n, count, observations in verify():
        print(f'n={n}: {count} concrete DAGs, {observations} LSA restrictions checked')
