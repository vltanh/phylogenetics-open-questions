#!/usr/bin/env python3
"""Independent exact checks on finite synthetic words and aligned chains."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from verify import Markov, chain_alignment, chain_value, fit_blocks, independent_rows, odds_tables, prefix_maximum


SYMBOLS = (0, 1)
PAIRS = tuple(product(SYMBOLS, repeat=2))


def probability(model, word):
    if not word:
        return Q(1)
    result = model.initial[word[0]]
    for k in range(1, len(word)):
        result *= model.transition[word[k - 1]][word[k]]
    return result


def chains(x, y):
    """Enumerate order-preserving matches and cut any gaps between fragments."""
    yield ()
    for size in range(1, min(len(x), len(y)) + 1):
        for ii in combinations(range(len(x)), size):
            for jj in combinations(range(len(y)), size):
                for cuts in product((False, True), repeat=size - 1):
                    if any(not cut and (ii[k + 1] != ii[k] + 1 or jj[k + 1] != jj[k] + 1)
                           for k, cut in enumerate(cuts)):
                        continue
                    start = 0
                    words = []
                    for end, cut in enumerate((*cuts, True), 1):
                        if cut:
                            words.append(tuple((x[i], y[j]) for i, j in zip(ii[start:end], jj[start:end])))
                            start = end
                    yield tuple(words)


def check_chain_objectives(null, alternative):
    tables = odds_tables(null, alternative)
    rows = [(0, 1), (0, 0, 1), (1, 0, 0, 1, 1), (), (1,)]
    for x, y, penalty in product(rows, rows, (Q(1), Q(8, 7), Q(3))):
        values = [tuple(probability(alternative, z) / (penalty * probability(null, z)) for z in c)
                  for c in chains(x, y)]
        optimum = max(map(prod, values))
        assert max(prod(max(1, w) for w in value) for value in values) == optimum
        assert chain_alignment(x, y, tables, penalty)[0] == optimum
        assert chain_value(x, y, tables, penalty) == optimum


def check_scan(left, right, null, alternative):
    tables = odds_tables(null, alternative)
    m, n = 3, 4
    starts = tuple(product(range(m), range(n)))
    level = Q(3, 4)
    hit = Q()
    fixed_mass = dict.fromkeys(starts, Q())
    for x, y in product(product(SYMBOLS, repeat=m), product(SYMBOLS, repeat=n)):
        weight = probability(left, x) * probability(right, y)
        scanned = []
        for i, j in starts:
            ratios = [
                probability(alternative, z) / probability(null, z)
                for k in range(1, min(m - i, n - j) + 1)
                for z in [tuple(zip(x[i:i + k], y[j:j + k]))]
            ]
            scanned.extend(ratios)
            if max(ratios) >= m * n / level:
                fixed_mass[i, j] += weight
        assert prefix_maximum(x, y, tables) == max(1, *scanned)
        if max(scanned) >= m * n / level:
            hit += weight

    assert 0 < hit <= sum(fixed_mass.values()) <= level
    for i, j in starts:
        horizon = min(m - i, n - j)
        direct_mass = Q()
        for word in product(PAIRS, repeat=horizon):
            if any(probability(alternative, word[:k]) * level >= m * n * probability(null, word[:k])
                   for k in range(1, horizon + 1)):
                direct_mass += probability(null, word)
        assert fixed_mass[i, j] == direct_mass <= level / (m * n)


def check_no_cross_block_transition(null):
    fitted = fit_blocks(null, [((PAIRS[0],), Q(2)), ((PAIRS[1], PAIRS[2]), Q(3))], Q(1))
    assert fitted.transition[PAIRS[0]] == null.transition[PAIRS[0]]
    assert fitted.transition[PAIRS[1]][PAIRS[2]] == (3 + null.transition[PAIRS[1]][PAIRS[2]]) / 4
    assert all(sum(row.values()) == 1 for row in fitted.transition.values())


if __name__ == "__main__":
    left = Markov({0: Q(4, 7), 1: Q(3, 7)},
                  {0: {0: Q(3, 4), 1: Q(1, 4)}, 1: {0: Q(1, 3), 1: Q(2, 3)}})
    right = Markov({0: Q(2, 5), 1: Q(3, 5)},
                   {0: {0: Q(1, 4), 1: Q(3, 4)}, 1: {0: Q(1, 2), 1: Q(1, 2)}})
    null = independent_rows(left, right)
    peak = {p: Q(97, 100) if p == (0, 0) else Q(1, 100) for p in PAIRS}
    alternative = Markov(peak, dict.fromkeys(PAIRS, peak))
    check_chain_objectives(null, alternative)
    check_scan(left, right, null, alternative)
    check_no_cross_block_transition(null)
    print("Exact stationary start marginals, scan union bound, and chain objectives passed")
