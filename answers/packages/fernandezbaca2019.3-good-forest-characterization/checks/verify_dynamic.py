#!/usr/bin/env python3
"""Independent finite checks of the proposed monotone MSF reduction."""
from itertools import combinations
from random import Random
from pathlib import Path
import json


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
    for m in range(1, 101):
        # z=0; each block has root, cherry parent, left taxon, right taxon.
        edges = []
        for i in range(m):
            root, cherry, left, right = (4*i+j for j in range(1, 5))
            edges += [(0, root), (root, cherry), (cherry, left), (cherry, right)]
        n = 4*m+1
        assert len(edges) == forest_rank(n, edges) == n-1
        roots = {4*i+1 for i in range(m)}
        cherries = {4*i+2 for i in range(m)}
        assert all(sum(v in edge for edge in edges) == 2 for v in roots)
        after = [e for e in edges if not (set(e) & roots)]
        assert forest_rank(n, after) == len(after) == 2*m
        assert all(sum(v in edge for edge in after) == 2 for v in cherries)
        # Each corresponding IDPP column has two ones and one known zero.
        columns = [[1 if taxon in {2*i+1, 2*i+2} else 0 if taxon == 0 else None
                    for taxon in range(2*m+1)] for i in range(m)]
        assert all(col.count(1) == 2 and col.count(0) == 1 for col in columns)
        assert all(sum(col[taxon] == 1 for col in columns) == 1
                   for taxon in range(1, 2*m+1))
    report = {'status': 'passed', 'marked_graphs': 100,
              'weighted_monotone_snapshots': snapshots,
              'rooted_triple_families': 100,
              'comparison': 'exhaustive original spanning forests',
              'decremental_msf_implemented': False, 'check_scope': 'independent forest-maintenance and rooted-triple checks'}
    Path(__file__).with_name('dynamic-verification.json').write_text(
        json.dumps(report, indent=2)+'\n')
    print(report)


if __name__ == '__main__':
    main()
