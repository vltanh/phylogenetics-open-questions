"""Checks from trivalent kernels and their acyclic rooted orientations."""

from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from reconstruct import Network, Query, edge, reconstruct, reconstruct_simple


def rooted(vertices, edges, targets):
    """Find a source component and exclude cycles of directed components."""
    component = {v: v for v in vertices}
    for a, b, d in edges:
        if not d:
            p, q = component[a], component[b]
            if p == q:
                return False
            component = {v: (p if c == q else c) for v, c in component.items()}
    terminal = [component[v] for v in targets]
    if len(set(terminal)) != len(terminal):
        return False
    todo = set(component.values())
    if len(todo - set(terminal)) != 1:
        return False
    arcs = {(component[a], component[b]) for a, b, d in edges if d}
    while todo:
        starts = todo - {b for a, b in arcs if a in todo}
        if not starts:
            return False
        todo -= starts
    return True


def shapes(k):
    kernels = [[(0, 1)] * 3] if k == 2 else [
        list(combinations(range(4), 2)),
        [(0, 1)] * 2 + [(2, 3)] * 2 + [(0, 2), (1, 3)]]
    base = 2*k-2
    seen = set()
    for core in kernels:
        for t in range(1, k+1):
            for marked in combinations(range(len(core)), t):
                fixed = [(v, base + i, True) for i, j in enumerate(marked) for v in core[j]]
                free = [e for j, e in enumerate(core) if j not in marked]
                for states in product(range(3), repeat=len(free)):
                    links = fixed + [edge(b, a, True) if s == 2 else edge(a, b, s == 1)
                                     for (a, b), s in zip(free, states)]
                    targets = Counter(b for _, b, d in links if d)
                    if len(targets) != k or set(targets.values()) != {2}:
                        continue
                    if not rooted(range(base + t), links, targets):
                        continue
                    canonical = min(tuple(sorted(edge(p[a], p[b], d) for a, b, d in links))
                                    for prefix in permutations(range(base))
                                    for suffix in permutations(range(base, base + t))
                                    for p in [prefix + suffix])
                    if canonical not in seen:
                        seen.add(canonical)
                        yield tuple(range(base, base+t)), canonical


def decorate(tips, links, lengths):
    fresh = max(tips)+1
    result, labels = set(), {}
    for t in tips:
        result.add(edge(t, fresh))
        labels["t"+str(t)] = fresh
        fresh += 1
    for (a, b, d), n in zip(links, lengths):
        for _ in range(n):
            result.update([edge(a, fresh), edge(fresh, fresh+1)])
            labels["v"+str(fresh)] = fresh+1
            a = fresh
            fresh += 2
        result.add(edge(a, b, d))
    assert len(result) == len(links) + 2*sum(lengths) + len(tips)
    return Network(labels, frozenset(result))


def check(k, net, rng):
    q = k + 2
    names = sorted(net.leaves)
    rng.shuffle(names)
    def observe(labels):
        assert len(labels) == min(q, len(names))
        return net.restricted(labels)
    oracle = Query(names, q, observe)
    recovered = reconstruct(names, oracle, q)
    assert recovered.signature() == net.signature(), (k, names, net.dump())
    return len(oracle.cache)


def stress(k, rng, trials):
    totals = []
    for tips, graph in shapes(k):
        for _ in range(trials):
            lengths = [rng.randrange(3) for _ in graph]
            for e in set(graph):
                if not sum(n for f, n in zip(graph, lengths) if f == e) and graph.count(e) > 1:
                    lengths[graph.index(e)] += 1
            while sum(lengths) + len(tips) < k+4:
                lengths[rng.randrange(len(graph))] += 1
            net = decorate(tips, graph, lengths)
            totals.append(check(k, net, rng))
            query = Query(net.leaves, k+2, net.restricted)
            assert reconstruct_simple(net.leaves, query, k+2).signature() == net.signature()
    return totals

def rank_checks(k):
    totals = 0
    for tips, graph in shapes(k):
        net = decorate(tips, graph, [1]*len(graph))
        U = frozenset(net.leaves)
        rank = {}
        for n in range(len(U), 2, -1):
            for sample in combinations(sorted(U), n):
                A = frozenset(sample)
                r = net.restricted(A).reticulation_count()
                greater = [rank[A | {y}] for y in U - A]
                assert all(r <= s <= k for s in greater)
                assert r == k or any(r < s for s in greater), (tips, graph, A, r)
                rank[A] = r
                totals += 1
    return totals


if __name__ == "__main__":
    rng = Random(783)
    for k in (2, 3):
        assert len(list(shapes(k))) == {2: 2, 3: 17}[k]
        samples = stress(k, rng, 3)
        print(f"Level {k} reconstruction passed for randomized decorations. "
              f"Largest query count {max(samples)}.")
        print(f"Level {k} rank augmentation passed for {rank_checks(k)} samples.")
