"""Independent dense GLS, raw spin covariance, and input-size checks."""

from fractions import Fraction as F
from itertools import combinations, product
import json
from math import log, prod
from random import Random

from cherry_gls import edge_key, fit, pilot_multipliers


def random_tree(n, rng):
    edges = {(0, n), (1, n), (2, n)}
    for new in range(3, n):
        u, v = rng.choice(sorted(edges))
        edges.remove((u, v))
        internal = n + new - 2
        edges.update(edge_key(a, internal) for a in (new, u, v))
    return sorted(edges)


def unweighted_paths(edges, root):
    tree = {}
    for i, j in edges:
        tree.setdefault(i, []).append(j)
        tree.setdefault(j, []).append(i)
    paths = {root: frozenset()}
    frontier = [root]
    for u in frontier:
        for v in tree[u]:
            if v not in paths:
                paths[v] = paths[u] | {edge_key(u, v)}
                frontier.append(v)
    return paths


def make_paths(edges, taxa):
    return {(u, v): unweighted_paths(edges, u)[v] for u, v in combinations(taxa, 2)}


def linear_solve(a, b):
    rows = [list(row) + list(right) for row, right in zip(a, b)]
    for i in range(len(a)):
        j = next(j for j in range(i, len(a)) if rows[j][i])
        rows[j], rows[i] = rows[i], rows[j]
        scale = rows[i][i]
        rows[i] = [x / scale for x in rows[i]]
        for j in range(len(a)):
            if j != i and rows[j][i]:
                scale = rows[j][i]
                rows[j] = [x - scale * y for x, y in zip(rows[j], rows[i])]
    return [row[len(a):] for row in rows]


def dense_oracle(rho, taxa):
    edges = sorted(rho)
    paths = make_paths(edges, taxa)
    design = [[F(edge in path) for edge in edges] for path in paths.values()]
    cov = [[prod(rho[e] for e in p & q) - 1 for q in paths.values()] for p in paths.values()]
    inv_cov_design = linear_solve(cov, design)
    gram = [[sum(row[i] * weighted[j] for row, weighted in zip(design, inv_cov_design))
             for j in range(len(edges))] for i in range(len(edges))]
    inverse_gram = linear_solve(gram, [[F(i == j) for j in range(len(edges))]
                                      for i in range(len(edges))])
    estimator = [list(row) for row in zip(*linear_solve(gram, [list(row) for row in zip(*inv_cov_design)]))]
    return {p: tuple(row) for p, row in zip(paths, estimator)}, {
        e: inverse_gram[i][i] for i, e in enumerate(edges)
    }


def exact_dense_checks(rng):
    arrays = choices = 0
    for n in range(3, 9):
        for _ in range(5):
            edges = random_tree(n, rng)
            rho = {e: 1 + F(rng.randrange(1, 12), rng.randrange(1, 11)) for e in edges}
            operator, variances = dense_oracle(rho, range(n))
            for i in range(4):
                if i == 0:
                    true_values = {e: F(rng.randrange(1, 8), 3) for e in edges}
                    paths = make_paths(edges, range(n))
                    y = {p: sum(true_values[e] for e in path) for p, path in paths.items()}
                    pilot = pilot_multipliers(rho, y, 0.01, 0.5)
                    assert all(abs(float(true_values[e]) - 0.25 * log(pilot[e]))
                               < 1e-12 for e in rho)
                else:
                    y = {pair: F(rng.randrange(-3, 17), rng.randrange(1, 12)) for pair in operator}
                    true_values = {e: sum(y[pair] * weights[j] for pair, weights in operator.items())
                                   for j, e in enumerate(edges)}
                for reverse in (False, True):
                    got, v = fit(rho, y, reverse_order=reverse)
                    assert got == true_values and v == variances
                    choices += 1
                arrays += 1
    return arrays, choices


def spin_checks(rng):
    covariances = configurations = 0
    for n in (3, 4, 5):
        for _ in range(7):
            taxa = range(n)
            edges = random_tree(n, rng)
            t = {e: F(rng.randrange(2, 10), 10) for e in edges}
            _, rho_paths = zip(*make_paths(edges, taxa).items())
            ordered_pairs = list(combinations(taxa, 2))
            traces = unweighted_paths(edges, 0)
            means = [prod(t[e] for e in path) for path in rho_paths]
            second = [[F(0) for _ in means] for _ in means]
            for spins in product((-1, 1), repeat=len(edges)):
                spin = dict(zip(edges, spins))
                probability = prod((1 + spin[e] * t[e]) / 2 for e in edges)
                leaf_values = {k: prod(spin[e] for e in traces[k]) for k in taxa}
                normalized = [leaf_values[u] * leaf_values[v] / means[a] - 1
                              for a, (u, v) in enumerate(ordered_pairs)]
                for i, x in enumerate(normalized):
                    for j in range(i + 1):
                        second[i][j] += probability * x * normalized[j]
                configurations += 1
            for i, first in enumerate(rho_paths):
                for j in range(i + 1):
                    second_path = rho_paths[j]
                    assert second[i][j] == prod(t[e] ** -2 for e in first & second_path) - 1
                    covariances += 1
    return configurations, covariances


def strict_example():
    k_multiplier, l_multiplier, stem = F(4), F(2), F(11, 10)
    pair_scale = F(3)
    uniform = [F(1, 2), F(1, 2)]
    blue = [F(1, 4), F(3, 4)]
    cov = [[pair_scale * stem * k_multiplier, pair_scale * stem],
           [pair_scale * stem, pair_scale * stem * l_multiplier]]

    def variance(weights):
        return sum(weights[i] * weights[j] * cov[i][j] for i in range(2) for j in range(2))

    gain = variance(uniform) - variance(blue)
    assert gain == F(33, 40)
    return {"uniform_minus_gls_contrast": str(gain), "gain_per_cherry_limb": str(gain / 4)}


def main():
    rng = Random(637164)
    arrays, choices = exact_dense_checks(rng)
    configurations, covariances = spin_checks(rng)
    print(json.dumps({
        "dense_gls_distance_arrays": arrays,
        "cherry_order_comparisons": choices,
        "exact_spin_configurations": configurations,
        "spin_covariance_entries": covariances,
        "quartet": strict_example(),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
