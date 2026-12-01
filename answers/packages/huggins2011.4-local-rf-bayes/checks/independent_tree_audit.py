#!/usr/bin/env python3
"""Independent full-tree audit; does not import the solver or its verifier."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random


def all_trees(n):
    taxa = range(1, n)  # the omitted anchor is taxon 0
    splits = [frozenset(c) for k in range(2, n - 1)
              for c in combinations(taxa, k)]
    def compatible(a, b):
        return a <= b or b <= a or a.isdisjoint(b)
    return [frozenset(c) for k in range(n - 2)
            for c in combinations(splits, k)
            if all(compatible(a, b) for a, b in combinations(c, 2))]


def main():
    rng = Random(32904)
    checks = 0
    for n in (4, 5, 6):
        domain = all_trees(n)
        assert len(domain) == {4: 4, 5: 26, 6: 236}[n]
        for _ in range(30):
            sample = rng.sample(domain, min(len(domain), rng.randrange(1, 7)))
            raw = [rng.randrange(1, 8) for _ in sample]
            p = [Q(v, sum(raw)) for v in raw]
            for cap in map(Q, ('1/2', '1', '3/2', '2', '5/2', '3', '4', '6')):
                def risk(tree):
                    return sum(p[i] * min(len(tree ^ t), cap)
                               for i, t in enumerate(sample))
                optimum = min(map(risk, domain))
                observed = frozenset().union(*sample)
                candidates = []
                for bits in range(1, 1 << len(sample)):
                    active = [i for i in range(len(sample)) if bits >> i & 1]
                    if not all(len(sample[i] ^ sample[j]) < 2 * cap
                               for i, j in combinations(active, 2)):
                        continue
                    mass = sum(p[i] for i in active)
                    majority = frozenset(s for s in observed if
                        2 * sum(p[i] for i in active if s in sample[i]) > mass)
                    assert majority in domain
                    candidates.append(risk(majority))
                assert min(candidates) == optimum
                for tree in domain:
                    if risk(tree) != optimum:
                        continue
                    active = [i for i in range(len(sample))
                              if len(tree ^ sample[i]) < cap]
                    assert active and tree <= observed
                    assert all(len(sample[i] ^ sample[j]) < 2 * cap
                               for i, j in combinations(active, 2))
                    mass = sum(p[i] for i in active)
                    for split in observed:
                        support = sum(p[i] for i in active if split in sample[i])
                        assert (2 * support >= mass) if split in tree else (2 * support <= mass)
                checks += 1
    print(f'PASS: {checks} independent full-tree posterior/cap checks')


if __name__ == '__main__':
    main()
