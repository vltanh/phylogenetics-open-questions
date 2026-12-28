"""Rational checks of empirical augmentation, predictive calibration and the quartet."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


def normalized(values):
    scale = sum(values)
    return tuple(v / scale for v in values)


def likelihood(row, counts):
    return prod(p**n for p, n in zip(row, counts, strict=True))


def posterior(table, prior, counts):
    return normalized(tuple(a * likelihood(row, counts)
                            for a, row in zip(prior, table, strict=True)))


def counts(word, width):
    c = Counter(word)
    return tuple(c[j] for j in range(width))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def draw_law(row, sample_size):
    law = Counter()
    for word in product(range(len(row)), repeat=sample_size):
        law[counts(word, len(row))] += prod(row[j] for j in word)
    return law


def rows_average(mix, rows):
    return tuple(sum(mix[y] * p[t] for y, p in rows.items())
                 for t in range(len(next(iter(rows.values())))))


def tv(a, b):
    return sum(abs(x - y) for x, y in zip(a, b, strict=True)) / 2


def verify_rejection(table, prior, x, y, center, post):
    proposal = posterior(table, prior, add(x, center))
    d = tuple(a - c for a, c in zip(y, center, strict=True))
    factors = [tuple(p**z for p in col) for z, col in zip(d, zip(*table), strict=True)]
    upper = prod(max(col) for col in factors)
    lower = prod(min(col) for col in factors)
    accepted = tuple(p * likelihood(row, d) / upper
                     for p, row in zip(proposal, table, strict=True))
    single = sum(accepted)
    assert 0 < lower / upper <= single <= 1
    assert normalized(accepted) == post
    for h in range(5):
        fallback = (1 - single)**h
        assert fallback <= (1 - lower / upper)**h
        assert tuple(
            sum(a * (1 - single)**j for j in range(h)) + fallback * goal
            for a, goal in zip(accepted, post, strict=True)
        ) == post


def verify_predictive():
    kinds = n_cells = n_row_bounds = 0
    for seed in range(5):
        table = tuple(normalized(tuple(F((2 + i * 11 + j * 7 + seed * 3) % 17 + 1)
                                       for j in range(3))) for i in range(4))
        prior = normalized(tuple(F(1 + (i + seed) % 5) for i in range(4)))
        for x in ((1, 1, 1), (2, 1, 0), (0, 0, 3)):
            px = posterior(table, prior, x)
            for m in range(4):
                by_state = [draw_law(row, m) for row in table]
                empirical = draw_law(tuple(F(c, sum(x)) for c in x), m)
                predictive = {y: sum(p * g[y] for p, g in zip(px, by_state, strict=True))
                              for y in by_state[0]}
                rows = {y: posterior(table, prior, add(x, y)) for y in predictive}
                assert rows_average(predictive, rows) == px
                anchored = rows_average(empirical, rows)
                mixed = {y: (2 * empirical[y] + predictive[y]) / 3 for y in rows}
                assert rows_average(mixed, rows) == tuple(
                    (2 * a + b) / 3 for a, b in zip(anchored, px, strict=True)
                )
                assert sum(empirical.values()) == sum(predictive.values()) == 1
                p_emp = tuple(empirical.values())
                p_pred = tuple(predictive[y] for y in empirical)
                eta = max(tv(a, b) for a, b in product(rows.values(), repeat=2))
                assert tv(anchored, px) <= eta * tv(p_emp, p_pred)
                for y, yp in product(rows, repeat=2):
                    # Squaring the rearranged (sqrt(b/a)-1)/(sqrt(b/a)+1)
                    # inequality avoids rounding in the sharp row bound.
                    v = tv(rows[y], rows[yp])
                    ratio = prod(max(p**(a-b) for p in column) /
                                 min(p**(a-b) for p in column)
                                 for a, b, column in zip(y, yp, zip(*table), strict=True))
                    assert (1 + v)**2 <= ratio * (1 - v)**2
                    n_row_bounds += 1
                for y, law in rows.items():
                    verify_rejection(table, prior, x, y, x, law)
                    n_cells += 1
                kinds += 1
    return kinds, n_cells, n_row_bounds


def cf_transition(fidelity, u, v):
    return (1 + fidelity * (1 if u == v else -1)) / 2


def cf_likelihood(cherry, v, pattern):
    pendants = F(3, 4)
    opposite = tuple(i for i in range(4) if i not in cherry)
    return sum(
        F(1, 2) * cf_transition(v, left, right) *
        prod(cf_transition(pendants, left, pattern[i]) for i in cherry) *
        prod(cf_transition(pendants, right, pattern[i]) for i in opposite)
        for left, right in product(range(2), repeat=2)
    )


def verify_quartets():
    patterns = tuple(product(range(2), repeat=4))
    table = (tuple(cf_likelihood((0, 1), F(143, 192), y) for y in patterns),
             tuple(cf_likelihood((0, 2), F(527, 576), y) for y in patterns))
    assert all(sum(row) == 1 and all(p > 0 for p in row) for row in table)
    i, j = (patterns.index(w) for w in ((0, 0, 1, 1), (0, 1, 0, 1)))
    assert [table[0][k] / table[1][k] for k in (i, j)] == [4, F(1, 2)]
    x = counts((i, j), len(patterns))
    resamples = [(counts((j, j), len(patterns)), F(1, 4)), (x, F(1, 2)),
                 (counts((i, i), len(patterns)), F(1, 4))]
    rell = sum(q for y, q in resamples if likelihood(table[0], y) > likelihood(table[1], y))
    assert rell == F(3, 4)
    for prior, ordinary, anchored in ((F(1, 3), F(1, 2), F(631, 1020)),
                                      (F(3, 5), F(3, 4), F(153, 196))):
        a = (prior, 1 - prior)
        px = posterior(table, a, x)[0]
        bag = sum(q * posterior(table, a, y)[0] for y, q in resamples)
        aug = sum(q * posterior(table, a, add(x, y))[0] for y, q in resamples)
        assert px == ordinary and aug == anchored > px
        assert (bag if prior == F(1, 3) else rell) == px


if __name__ == "__main__":
    kinds, n_cells, n_row_bounds = verify_predictive()
    verify_quartets()
    print(f"Checked {kinds} predictive identities, {n_cells} capped rejection laws, "
          f"{n_row_bounds} row bounds, and both quartet priors.")
