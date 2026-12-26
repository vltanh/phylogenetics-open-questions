"""Checks for the conditional site law, coalescent sampler and paired quartet experiment."""
import csv
from itertools import combinations, permutations, product
from math import exp, sqrt
from pathlib import Path

import numpy as np

import simulate as sim


SPLITS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
PAIRS = tuple(pair for split in SPLITS for pair in split)


def informative(bits):
    return next((i for i, ((a, b), (c, d)) in enumerate(SPLITS)
                 if bits[a] == bits[b] != bits[c] == bits[d]), None)


def check_states():
    """Sum over root, ancestral and tip states on clock trees of each labeled shape."""
    assert PAIRS == sim.PAIRS
    heights = [0.] * 4 + [.13, .77, 2.3]
    for a, b, c, d in permutations(range(4)):
        for children in (((a, b), (c, d), (4, 5)), ((a, b), (4, c), (5, d))):
            clades = [{i} for i in range(4)]
            edges = []
            for parent, (u, v) in enumerate(children, 4):
                clades.append(clades[u] | clades[v])
                edges.extend(((parent, u), (parent, v)))
            times = np.array([[next(heights[i] for i, group in enumerate(clades)
                                    if x in group and y in group) for x, y in PAIRS]])
            for rate in sim.RATES:
                same = {(i, j): (1 + exp(-rate * (heights[i] - heights[j]) / 2)) / 2
                        for i, j in edges}
                law = np.zeros(4)
                for s in product((0, 1), repeat=7):
                    prob = .5
                    for (i, j), p in same.items():
                        prob *= p if s[i] == s[j] else 1 - p
                    idx = informative(s)
                    law[3 if idx is None else idx] += prob
                np.testing.assert_allclose(law.sum(), 1, atol=2e-15, rtol=0)
                np.testing.assert_allclose(sim.split_law(times, rate)[0], law[:3],
                                           atol=2e-15, rtol=0)


def check_scores():
    """Compare plurality with minimum edge changes, including all tie orders."""
    patterns = list(product((0, 1), repeat=4))
    costs = np.array([[min((s[a] != x) + (s[b] != x) + (x != y)
                           + (s[c] != y) + (s[d] != y)
                           for x, y in product((0, 1), repeat=2))
                       for (a, b), (c, d) in SPLITS] for s in patterns])
    draws = np.random.default_rng(2457).multinomial(sim.SITES, [1/16] * 16, size=500)
    for i, s in enumerate(patterns):
        draws[i] = 0
        draws[i, i] = sim.SITES
    steps = draws @ costs
    counts = np.zeros((len(draws), 4), dtype=int)
    for i, s in enumerate(patterns):
        idx = informative(s)
        counts[:, 3 if idx is None else idx] += draws[:, i]

    class Fixed:
        def multinomial(self, n, p):
            assert n == sim.SITES and p.shape == counts.shape
            np.testing.assert_allclose(p.sum(axis=1), 1)
            return counts

        def random(self, shape):
            return np.broadcast_to(np.asarray(order) / 3, shape)

    times = np.tile([.3, .4, .8, .8, .8, .8], (len(draws), 1))
    for order in permutations(range(3)):
        estimates = sim.gene_estimates(times, .25, Fixed())
        expected = np.argmax(3 * (-steps) + np.array(order), axis=1)
        np.testing.assert_array_equal(estimates, expected)
    trees = np.array(list(product(range(3), repeat=6)))
    np.testing.assert_allclose(sim.species_loss(trees), loss_units(trees) / 6)


def four_point(times):
    """Minimum sum of opposite pair distances, omitting the common factor two."""
    scores = np.array([times[:, 2*i] + times[:, 2*i + 1] for i in range(3)])
    return scores.argmin(axis=0)


def check_means():
    """Fixed-seed diagnostic with a tolerance of six estimated standard errors."""
    rng = np.random.default_rng(71801)
    n = 100000

    def check(values, target):
        error = np.abs(values.mean(axis=0) - target)
        tol = 6 * values.std(axis=0, ddof=1) / sqrt(n) + 1e-13
        assert np.all(error <= tol), (error, tol)

    for f in (0., .04, .08, 1.):
        times = sim.kingman(n, f, rng)
        for triple in combinations(range(4), 3):
            cols = [PAIRS.index(x) for x in combinations(triple, 2)]
            ordered = np.sort(times[:, cols], axis=1)
            np.testing.assert_array_equal(ordered[:, 1], ordered[:, 2])
        expected = np.array([1, 1] + [1 + f] * 4)
        check(times, expected)
        topology = four_point(times)
        np.testing.assert_array_equal(topology, times.argmin(axis=1) // 2)
        discordant = exp(-2*f) / 3
        check(topology[:, None] == np.arange(3), [1 - 2*discordant, discordant, discordant])
        for tau, r in product((.2, 2.), sim.RATES):
            u = exp(-r*tau) / (1 + r)
            v = u * exp(-r*f)
            w = u**2 * (1 + 2*r/(3+r) * exp(-2*(1+r)*f))
            q = (1 - 2*u + w) / 8
            p = q + (u - v) / 2
            check(np.exp(-r*(tau + times)), [u, u, v, v, v, v])
            check(sim.split_law(tau + times, r), [p, q, q])


def loss_units(trees):
    """Species loss in sixths for a uniform decision among the maximizers."""
    a, b, c = np.array([np.bincount(row, minlength=3) for row in trees]).T
    return np.select([a < np.maximum(b, c), (a == b) & (a == c), (a == b) | (a == c)],
                     [6, 4, 3], default=0)


def check_table():
    """Recompute design means and paired standard errors using integer loss totals."""
    with Path(__file__).with_name("experiment.csv").open(newline="") as stream:
        rows = csv.DictReader(stream)
        for seed, (tau, f) in enumerate(product((.2, 2.), (.04, .08))):
            data = {}
            for batch in range(sim.REPS // 80):
                rng = np.random.default_rng([1648, seed, batch])
                times = tau + sim.kingman(80 * sim.LOCI, f, rng)
                truth = four_point(times).reshape(80, sim.LOCI)
                draws = [sim.gene_estimates(times, r, rng).reshape(truth.shape)
                         for r in sim.RATES]
                control = loss_units(draws[0])
                designs = {"true_gene": truth, "conserved": draws[0]}
                for rate, draw in zip(sim.RATES[1:], draws[1:]):
                    half = sim.LOCI // 2
                    mix = draw.copy()
                    mix[:, :half] = draws[0][:, :half]
                    designs[f"mix_{rate:g}"] = mix
                    designs[f"all_{rate:g}"] = draw
                for name, trees in designs.items():
                    units = loss_units(trees)
                    diff = units - control
                    totals = data.setdefault(name, np.zeros(4, dtype=np.int64))
                    totals += [np.count_nonzero(trees != truth), units.sum(),
                               diff.sum(), diff @ diff]
            n = sim.REPS
            for name, (genes, loss, change, squares) in data.items():
                row = next(rows)
                assert (float(row["tau"]), float(row["f"]), row["design"]) == (tau, f, name)
                se = sqrt((n * squares - change**2) / (n-1)) / (6*n)
                actual = [genes / (sim.LOCI*n), loss / (6*n), change / (6*n), se]
                reported = [float(row[k]) for k in ("gene_error", "species_error",
                                                   "change", "paired_se")]
                np.testing.assert_allclose(reported, actual, atol=5.00001e-7, rtol=0)
        assert next(rows, None) is None


if __name__ == "__main__":
    check_states()
    check_scores()
    check_means()
    check_table()
    print("Conditional laws, parsimony scores, coalescent means and paired estimates verified.")
