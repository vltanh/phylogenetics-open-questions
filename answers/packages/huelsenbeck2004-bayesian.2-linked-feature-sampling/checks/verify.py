#!/usr/bin/env python3
"""Exact replay of the subset transform and the discrete birth/death kernel."""

from fractions import Fraction as Q
from itertools import product
from random import Random


def submasks(mask):
    subset = mask
    while subset:
        yield subset
        subset = (subset - 1) & mask
    yield 0


def set_partitions(mask):
    if not mask:
        yield ()
        return
    pivot = mask & -mask
    for companions in submasks(mask ^ pivot):
        block = pivot | companions
        for rest in set_partitions(mask ^ block):
            yield (block, *rest)


def fast_normalizers(weights):
    n = (len(weights) - 1).bit_length()
    assert len(weights) == 1 << n
    ranked = [[Q(0)] * (n + 1) for _ in weights]
    for mask in range(1, len(weights)):
        ranked[mask][mask.bit_count()] = weights[mask]
    for i in range(n):
        bit = 1 << i
        for s in range(len(weights)):
            if s & bit:
                ranked[s] = [x + y for x, y in zip(ranked[s], ranked[s ^ bit])]
    for s, coeff in enumerate(ranked):
        exp = [Q(1)]
        for k in range(1, n + 1):
            exp.append(sum(j * coeff[j] * exp[k - j] for j in range(1, k + 1)) / k)
        ranked[s] = exp
    for i in range(n):
        bit = 1 << i
        for s in range(len(weights)):
            if s & bit:
                ranked[s] = [x - y for x, y in zip(ranked[s], ranked[s ^ bit])]
    return [ranked[s][s.bit_count()] for s in range(len(weights))]


def product_weight(weights, partition):
    value = Q(1)
    for b in partition:
        value *= weights[b]
    return value


def check_subset():
    rng = Random(1043)
    cases = 0
    for n in range(8):
        for _ in range(4):
            weights = [Q(0)] + [Q(rng.randrange(5), rng.randrange(1, 6)) for _ in range((1 << n) - 1)]
            totals = fast_normalizers(weights)
            for s, got in enumerate(totals):
                want = sum(product_weight(weights, p) for p in set_partitions(s))
                assert got == want
                if s:
                    pivot = s & -s
                    assert got == sum(weights[b | pivot] * totals[s ^ b ^ pivot]
                                      for b in submasks(s ^ pivot))
            all_bits = (1 << n) - 1
            for i in range(n):
                for j in range(i):
                    pair = (1 << i) | (1 << j)
                    closed = sum(weights[b | pair] * totals[all_bits ^ b ^ pair]
                                 for b in submasks(all_bits ^ pair))
                    brute = sum(product_weight(weights, p) for p in set_partitions(all_bits)
                                if any((b & pair) == pair for b in p))
                    assert closed == brute
            cases += len(weights)
    print(f'{cases} subset normalizers verified against partition enumeration')


def check_reversibility():
    n = 3
    full = (1 << n) - 1
    base = (Q(1, 3), Q(2, 3))
    w = [Q(0), Q(3), Q(5), Q(2), Q(4), Q(7), Q(2), Q(1)]

    def unnormalized_prior(state):
        value = Q(1)
        for mask, theta in state:
            value *= w[mask] * base[theta]
        return value

    def likelihood(state):
        value = Q(1)
        for mask, theta in state:
            for i in range(n):
                if mask & (1 << i):
                    value *= Q(i + 1 + theta, n + 2)
        return value

    def remove(state, bit):
        return tuple(sorted((b & ~bit, v) for b, v in state if b & ~bit))

    all_states = [tuple(sorted(zip(partition, theta)))
                  for partition in set_partitions(full)
                  for theta in product(range(len(base)), repeat=len(partition))]
    checked = 0
    for i in range(n):
        bit = 1 << i
        for x in all_states:
            fiber = [y for y in all_states if remove(x, bit) == remove(y, bit)]
            normalizer = sum(unnormalized_prior(y) for y in fiber)
            for y in fiber:
                lx, ly = likelihood(x), likelihood(y)
                qxy = unnormalized_prior(y) / normalizer
                qyx = unnormalized_prior(x) / normalizer
                assert unnormalized_prior(x) * lx * qxy * min(1, ly / lx) == (
                    unnormalized_prior(y) * ly * qyx * min(1, lx / ly))
                if x != y:
                    vx = next(v for b, v in x if b & bit)
                    vy = next(v for b, v in y if b & bit)
                    assert ly / lx == Q(i + 1 + vy, i + 1 + vx)
                checked += 1
    print(f'{checked} exact conditional birth/death flux equalities checked')


if __name__ == '__main__':
    check_subset()
    check_reversibility()
