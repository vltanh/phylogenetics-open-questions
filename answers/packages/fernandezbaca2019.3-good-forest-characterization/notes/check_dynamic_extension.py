#!/usr/bin/env python3
"""Independent finite checks of the monotone MSF reduction."""
from itertools import combinations
from random import Random


class DSU:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, a):
        while self.p[a] != a:
            self.p[a] = self.p[self.p[a]]
            a = self.p[a]
        return a

    def join(self, a, b):
        a, b = self.find(a), self.find(b)
        if a == b:
            return False
        self.p[a] = b
        return True


def forest_rank(n, edges):
    d = DSU(n)
    return sum(d.join(u, v) for u, v in edges)


def brute_penalty(n, edges, marked, weights):
    rank = forest_rank(n, edges)
    answer = None
    for subset in combinations(edges, rank):
        if forest_rank(n, subset) != rank:
            continue
        degree = [0] * n
        for u, v in subset:
            degree[u] += 1
            degree[v] += 1
        assert all(degree[s] in (1, 2) for s in marked)
        value = sum(weights[s] for s in marked if degree[s] == 2)
        answer = value if answer is None else min(answer, value)
    assert answer is not None
    return answer


def gadget_forest(n, original, alive, marked, weights):
    expanded = []
    for i in alive:
        u, v, owner = original[i]
        a = n + i
        future = 0 if owner is None else weights[owner]
        # type 0 is the mandatory auxiliary edge; 1/2 project to original i.
        expanded.extend([(0, a, v, 0, i), (1 + future, u, a, 2, i)])
        if owner not in marked:
            expanded.append((1, u, v, 1, i))
    d = DSU(n + len(original))
    selected = [e for e in sorted(expanded) if d.join(e[1], e[2])]
    assert {e[4] for e in selected if e[3] == 0} == set(alive)
    projected = [e[4] for e in selected if e[3] != 0]
    assert len(projected) == len(set(projected))
    edges = [(original[i][0], original[i][1]) for i in projected]
    assert len(edges) == forest_rank(n, edges)
    assert len(edges) == forest_rank(n, [(original[i][0], original[i][1]) for i in alive])
    degree = [0] * n
    for u, v in edges:
        degree[u] += 1
        degree[v] += 1
    penalty = sum(weights[s] for s in marked if degree[s] == 2)
    assert sum(e[0] for e in selected) == len(edges) + sum(weights[s] for s in marked) + penalty
    return penalty


def main():
    rng = Random(201903)
    snapshots = 0
    for _ in range(100):
        core, markers = 4, 3
        n = core + markers
        original = [(u, v, None) for u, v in combinations(range(core), 2)
                    if rng.randrange(3) == 0]
        for s in range(core, n):
            for v in rng.sample(range(core), 2):
                original.append((s, v, s))
        weights = {s: rng.randrange(1, 5) for s in range(core, n)}
        alive = set(range(len(original)))
        unmarked, marked = set(range(core, n)), set()
        while True:
            edges = [(original[i][0], original[i][1]) for i in alive]
            assert gadget_forest(n, original, alive, marked, weights) == brute_penalty(
                n, edges, marked, weights)
            snapshots += 1
            if not unmarked and not marked:
                break
            if unmarked and (not marked or rng.randrange(2)):
                s = rng.choice(sorted(unmarked))
                unmarked.remove(s)
                marked.add(s)
            else:
                s = rng.choice(sorted(marked))
                marked.remove(s)
                alive = {i for i in alive if original[i][2] != s}
    print({'marked_graphs': 100, 'weighted_monotone_snapshots': snapshots,
           'comparison': 'exhaustive original spanning forests', 'passed': True})


if __name__ == '__main__':
    main()
