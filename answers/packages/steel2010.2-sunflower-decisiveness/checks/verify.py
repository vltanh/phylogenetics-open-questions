#!/usr/bin/env python3
"""Independent actual-tree and raw Pólya-history checks; no floating point."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import prod
from calculate import exact, occupancy_coefficients


def binary_trees(n):
    trees = [frozenset(((-1, 0), (-1, 1), (-1, 2)))]
    for leaf in range(3, n):
        inner = 1 - leaf
        new = []
        for edges in trees:
            for x, y in edges:
                more = {tuple(sorted((inner, x))), tuple(sorted((inner, y))),
                        tuple(sorted((inner, leaf)))}
                new.append((edges - {(x, y)}) | more)
        trees = new
    assert len(trees) == prod(range(3, 2 * n - 4, 2))
    return trees


def restricted_splits(edges, leaves):
    adj = defaultdict(set)
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    splits = set()
    for u, v in edges:
        seen, todo = {v}, [u]
        side = set()
        while todo:
            x = todo.pop()
            if x in seen:
                continue
            seen.add(x)
            if x in leaves:
                side.add(x)
            todo.extend(adj[x] - seen)
        other = leaves - side
        if len(side) >= 2 and len(other) >= 2:
            a, b = tuple(sorted(side)), tuple(sorted(other))
            splits.add(min(a, b))
    return tuple(sorted(splits))


def tree_check(core, petals):
    n = core + sum(petals)
    covers, nxt = [], core
    for m in petals:
        covers.append(set(range(core)) | set(range(nxt, nxt + m)))
        nxt += m
    trees = binary_trees(n)
    profiles = Counter(tuple(restricted_splits(t, s) for s in covers) for t in trees)
    p = Fraction(sum(v for v in profiles.values() if v == 1), len(trees))
    expected = exact(core, petals)['probability']
    assert p == expected, (core, petals, p, expected)
    return len(trees)


def raw_urn(e, colors):
    n = len(colors)
    denominator = prod(e + 2 * s for s in range(n))
    weights = {}
    for assignment in product(range(e), repeat=n):
        load = [0] * e
        w = 1
        for b in assignment:
            w *= 1 + 2 * load[b]
            load[b] += 1
        weights[assignment] = w
    assert sum(weights.values()) == denominator
    good = sum(w for f, w in weights.items()
               if all(f[i] != f[j] for i in range(n) for j in range(i + 1, n)
                      if colors[i] != colors[j]))
    return Fraction(good, denominator), len(weights)


def main():
    tree_cases = [(3, [1, 1]), (3, [1, 1, 1]), (3, [2, 1]),
                  (3, [2, 1, 1]), (3, [2, 2, 1]), (3, [3, 1, 1]),
                  (3, [1, 1, 1, 1, 1]), (4, [1, 1, 1]), (4, [2, 1, 1]),
                  (4, [2, 2]), (5, [1, 1, 1]), (5, [2, 1])]
    total_trees = sum(tree_check(k, ms) for k, ms in tree_cases)
    urn_cases = assignments = 0
    for k in (3, 4):
        for ms in ([1, 1], [1, 1, 1], [2, 1], [2, 2], [2, 1, 1], [3, 1, 1]):
            colors = sum(([i] * m for i, m in enumerate(ms)), [])
            p, count = raw_urn(2 * k - 3, colors)
            assert p == exact(k, ms)['probability']
            urn_cases += 1
            assignments += count
    arithmetic = 0
    for core in range(3, 12):
        for petals in product(range(5), repeat=4):
            result = exact(core, petals)
            p = result['probability']
            assert 0 <= p <= 1
            assert (p > 0) == (sum(m > 0 for m in petals) <= 2 * core - 3)
            assert exact(core, list(reversed(petals)))['probability'] == p
            arithmetic += 1
    for m in range(1, 40):
        coeff = occupancy_coefficients(m, m)
        assert coeff[0] == 0 and coeff[-1] == 1
        assert coeff[1] == prod(range(1, 2 * m, 2))
    print(f'PASS: {len(tree_cases)} actual-tree profiles, {total_trees} trees; '
          f'{urn_cases} raw-urn profiles, {assignments} assignments; '
          f'{arithmetic} exact range/capacity/symmetry profiles; 39 coefficient checks.')


if __name__ == '__main__':
    main()
