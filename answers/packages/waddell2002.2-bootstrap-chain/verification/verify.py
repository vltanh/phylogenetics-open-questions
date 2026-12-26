"""Exact checks of the cached bootstrap chain on finite score tables."""

import itertools as it
import math
from fractions import Fraction as F
from random import Random

from bootstrap_chain import CachedBootstrap, conditional


def site_probability(pattern, split, fidelity):
    def p(edge, x, y):
        return (1 + (fidelity[edge] if x == y else -fidelity[edge])) / 2

    u, v, w, z = split
    return sum(
        p(4, x, y) * p(0, x, pattern[u]) * p(1, x, pattern[v])
        * p(2, y, pattern[w]) * p(3, y, pattern[z]) / 2
        for x, y in it.product(range(2), repeat=2)
    )


def quartet():
    original_patterns = [(0, 0, 0, 1), (0, 0, 1, 0)]
    specifications = [
        ((0, 1, 2, 3), (2, 8, 2, 1, 8)),
        ((0, 2, 1, 3), (2, 9, 7, 3, 5)),
        ((0, 3, 1, 2), (8, 8, 6, 4, 7)),
    ]
    table = [
        tuple(site_probability(pattern, split, tuple(F(a, 10) for a in fidelity))
              for pattern in original_patterns)
        for split, fidelity in specifications
    ]
    assert table == [
        (F(1521, 20000), F(1321, 20000)),
        (F(5761, 80000), F(3211, 80000)),
        (F(279, 10000), F(919, 10000)),
    ]
    assert math.prod(table[0]) > math.prod(table[1]) > math.prod(table[2])
    scores = [tuple(row[i] * row[j] for row in table) for i, j in it.product(range(2), repeat=2)]
    weights = (F(1),) * 3
    target = tuple(sum(column) / 4 for column in zip(*(conditional(s, weights, None) for s in scores)))
    assert target == (F(3, 4), F(0), F(1, 4))
    mix = tuple(sum(column) / 4 for column in zip(*(conditional(s, weights, 1) for s in scores)))
    proposals = []
    for a in range(3):
        row = [F(0)] * 3
        for b in range(3):
            if a == b:
                continue
            row[b] = F(1, 2) if scores[1][b] > scores[1][a] else F(1, 8) * sum(s[b] > s[a] for s in scores)
        row[a] = 1 - sum(row)
        proposals.append(row)
    law = (F(4, 5), F(4, 45), F(1, 9))
    assert tuple(sum(x * y for x, y in zip(law, column)) for column in zip(*proposals)) == law
    assert law[0] * proposals[0][1] != law[1] * proposals[1][0]
    print("CFN winner", target, "bagged posterior", tuple(round(float(x), 6) for x in mix),
          "pair-acceptance stationary law", law)
    return table


def verify_detailed_balance(table):
    count = 0
    for m in range(1, 5):
        states = list(it.product(range(2), repeat=m))
        for refresh in range(1, m + 1):
            denom = math.comb(m, refresh) * 2 ** refresh
            for power in (0, 1, 3, None):
                prior = (F(2), F(1), F(3))
                probs = {w: conditional([math.prod(row[i] for i in w) for row in table], prior, power)
                         for w in states}
                outgoing = {w: F(0) for w in states}
                for w, w_prime in it.product(states, repeat=2):
                    d = sum(a != b for a, b in zip(w, w_prime))
                    p = F(math.comb(m - d, refresh - d), denom) if d <= refresh else F(0)
                    outgoing[w] += p
                    for j, k in it.product(range(3), repeat=2):
                        forward = probs[w][j] * p * probs[w_prime][k]
                        reverse = probs[w_prime][k] * p * probs[w][j]
                        assert forward == reverse
                        count += 1
                assert all(p == 1 for p in outgoing.values())
    return count


def verify_refresh_cache(table):
    rng = Random(2)
    count = 0
    for m in range(1, 7):
        for r in range(1, m + 1):
            for anchor in (False, True):
                chain = CachedBootstrap(table, (1, 3, 2), [rng.randrange(2) for _ in range(m)], anchor)
                for _ in range(20):
                    chain.refresh(rng, r)
                    recomputed = [math.prod(row[i] for i in chain.indices) * (math.prod(row) if anchor else 1)
                                  for row in table]
                    assert chain.scores == recomputed
                    count += 1
    return count


def verify_covariance():
    count = 0
    for m in range(1, 5):
        rng = Random(2814 + m)
        states = list(it.product(range(2), repeat=m))
        values = [F(rng.randrange(200), 17) for _ in states]
        average = sum(values) / len(states)
        subsets = [a for d in range(m + 1) for a in it.combinations(range(m), d)]
        components = {}
        for sub in subsets:
            conditional_mean = [sum(value for x, value in zip(states, values)
                                    if all(x[i] == w[i] for i in sub)) / (2 ** (m - len(sub)))
                                for w in states]
            components[sub] = [
                mu - sum(component[j] for prev, component in components.items()
                         if set(prev) <= set(sub))
                for j, mu in enumerate(conditional_mean)
            ]
        for r in range(1, m + 1):
            eigenvalue = [F(math.comb(m - d, r), math.comb(m, r)) for d in range(m + 1)]
            denom = math.comb(m, r) * 2 ** r
            kernel = []
            for x in states:
                row = []
                for y in states:
                    d = sum(a != b for a, b in zip(x, y))
                    row.append(F(math.comb(m - d, r - d), denom) if d <= r else F(0))
                kernel.append(row)
            advanced = values
            for time in range(7):
                direct = sum((x - average) * (y - average)
                             for x, y in zip(values, advanced)) / len(states)
                spectral = sum(eigenvalue[len(sub)] ** time * sum(x ** 2 for x in component) / len(states)
                               for sub, component in components.items() if sub)
                assert direct == spectral
                advanced = [sum(x * y for x, y in zip(row, advanced)) for row in kernel]
                count += 1
    return count


if __name__ == "__main__":
    table = quartet()
    print(verify_detailed_balance(table), "exact transition flux checks")
    print(verify_refresh_cache(table), "exact incremental score checks")
    print(verify_covariance(), "exact covariance checks")
