"""Exact moment, clique, and PH feasibility checks."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from solver import (clique, condition, expected_potential, group_matrix, largest_clique,
                    matchings, mate, repair, round_certificate, unique_rows)


def phi(M, scale):
    if scale >= M:
        return F(0)
    ratio = F(scale, M)
    return (1 - ratio**2)**M + (1 - ratio)**(2*M)


def supports(g, h):
    return all(s == 2 or s == a for s, a in zip(g, h))


def explains(g, values):
    return any(supports(g, h) and mate(g, h) in values for h in values)


def uniform_certificate(instance):
    x = [F(0)] * len(instance.haplotypes)
    for i in instance.forced:
        x[i] = F(1)
    y = []
    for family in instance.families:
        value = F(1, len(family))
        y.append([value] * len(family))
        for u, v in family:
            x[u], x[v] = max(x[u], value), max(x[v], value)
    return x, y


def exhaustive_potential(probabilities, families):
    mean = 0
    for bits in product((0, 1), repeat=len(probabilities)):
        p = 1
        for bit, v in zip(bits, probabilities):
            p *= v if bit else (1 - v)
        score = sum(bits)
        for family in families:
            score += not any(bits[u] and bits[v] for u, v in family)
            score += not any(bits[u] or bits[v] for u, v in family)
        mean += p * score
    return mean


def moments():
    D = ((2, 2, 0), (2, 0, 2), (0, 2, 2), (0, 0, 0), (2, 0, 2))
    instance = matchings(D)
    x, y = uniform_certificate(instance)
    for scale in (F(1), F(3, 2), F(2), F(3)):
        p = [min(1, scale * a) for a in x]
        expected = expected_potential(p, instance.families)
        assert expected == exhaustive_potential(p, instance.families)
        selected = condition(p, instance.families)
        assert expected_potential([int(i in selected) for i in range(len(p))],
                                  instance.families) <= expected
        repaired = repair(selected, instance.families)
        assert len(repaired) <= expected
        result = round_certificate(instance, x, y, scale)
        assert result == {instance.haplotypes[i] for i in repaired}
        assert all(explains(g, result) for g in D)

    rng = Random(20261203)
    for M in (1, 2, 4, 8, 16):
        for _ in range(20):
            weights = [rng.randrange(1, 100) for _ in range(M)]
            y = [F(v, sum(weights)) for v in weights]
            family = tuple((2*i, 2*i+1) for i in range(M))
            for a in (1, 2, 3, M):
                p = [min(1, F(a) * value) for value in y for _ in range(2)]
                assert expected_potential(p, (family,)) - sum(p) <= phi(M, a)


def grouping():
    rng = Random(20261203)
    columns = tuple(product((0, 1, 2), repeat=4))
    for ell in (1, 2, 3, 4):
        for _ in range(75):
            draw = rng.sample(columns, 12)
            count = [0] * 4
            rows = []
            for g in draw:
                positions = [j for j, c in enumerate(g) if c == 2]
                if all(count[j] < ell for j in positions):
                    rows.append(g)
                    for j in positions:
                        count[j] += 1
            rows = unique_rows(rows)
            C = largest_clique(rows, ell)
            assert clique(C)
            assert not any(clique(g) for g in combinations(rows, len(C) + 1))
            for T in (2, 3, 5):
                for hint in (None, ell):
                    H = group_matrix(rows, T, hint)
                    assert all(explains(g, H) for g in rows)
    assert F(28906587241, 8589934592) == 2 + F(9, 4) * phi(8, 2) < F(1683, 500)
    assert 2 + F(9, 4) * phi(4, 2) == F(1393, 512)


if __name__ == "__main__":
    moments()
    grouping()
    print("Exact conditional moments, 400 per-row inequalities, and 300 compatibility instances checked.")
