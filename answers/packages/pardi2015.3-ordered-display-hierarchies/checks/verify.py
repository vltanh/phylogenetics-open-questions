"""Exact checks of lag recovery, Fig. S10 and the correlation emission matrix."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

import chains
import network
import sites


def paths(tree):
    if isinstance(tree, str):
        return {tree: ()}
    vertex, p, rho, left, right = tree
    result = {}
    for child, branch_mass in [(left, p), (right, 1-p)]:
        for label, path in paths(child).items():
            result[label] = ((vertex, branch_mass, rho), *path)
    return result


def solve(matrix, rhs):
    augmented = [list(row) + [b] for row, b in zip(matrix, rhs)]
    for i in range(len(augmented)):
        pivot = next(j for j in range(i, len(augmented)) if augmented[j][i])
        augmented[i], augmented[pivot] = augmented[pivot], augmented[i]
        scale = augmented[i][i]
        augmented[i] = [x / scale for x in augmented[i]]
        for j in range(len(augmented)):
            if j != i:
                scale = augmented[j][i]
                augmented[j] = [x - scale*y for x, y in zip(augmented[j], augmented[i])]
    return [row[-1] for row in augmented]


def covariance(path, lag):
    return self_return(path, lag) - prod(p for _, p, _ in path)**2


def self_return(path, lag):
    return prod(p * (p + rho**lag * (1-p)) for _, p, rho in path)


def lag_determinant(path):
    return covariance(path, 0) * covariance(path, 2) - covariance(path, 1)**2


def main():
    p, q = F(2, 5), F(1, 3)
    r, s = 1 - (1-p)*(1-q), p / (1 - (1-p)*(1-q))
    left = paths(("v", p, F(1, 2), "T1", ("u", q, F(1, 2), "T3", "T2")))
    right = paths(("v", r, F(1, 3), ("u", s, F(-1, 3), "T1", "T3"), "T2"))
    assert all(self_return(left[i], 0) == self_return(right[i], 0) for i in left)
    assert lag_determinant(left["T1"]) == 0 < lag_determinant(right["T1"])

    model = (
        "v", F(2, 5), F(1, 2),
        ("u", F(1, 2), F(-1, 2), "a", "b"),
        ("w", F(1, 2), F(1, 2), "c",
         ("z", F(1, 2), F(1, 4), "d", "e")),
    )

    def desc_paths(group):
        """Include the branch identity, even for equally weighted leaf siblings."""
        if isinstance(group, str):
            return {group: ()}
        v, p0, rho, a, b = group
        return {
            label: ((v, p, rho, side), *path)
            for side, p, child in [(0, p0, a), (1, 1-p0, b)]
            for label, path in desc_paths(child).items()
        }

    tree_paths = desc_paths(model)
    recovered = {}
    for i, j in combinations(tree_paths, 2):
        a, b = tree_paths[i], tree_paths[j]
        pi = prod(p for _, p, _, _ in a)
        pj = prod(p for _, p, _, _ in b)
        factors = []
        for (v, p, rho, si), (w, _, _, sj) in zip(a, b):
            assert v == w
            if si != sj:
                factors.append((-1, rho))
                break
            factors.append(((1-p)/p, rho))
        terms = {}
        for choices in product([0, 1], repeat=len(factors)):
            coefficient = prod(c for (c, _), keep in zip(factors, choices) if keep)
            base = prod(rho for (_, rho), keep in zip(factors, choices) if keep)
            terms[base] = terms.get(base, F(0)) + coefficient
        terms = {base: c for base, c in terms.items() if c}
        samples = [pair_exact(a, b, k) / (pi*pj) for k in range(16)]
        assert samples == [sum(c * base**k for base, c in terms.items()) for k in range(16)]

        n = len(terms)
        hankel = [[samples[i+j] for j in range(n)] for i in range(n)]
        coefficients = solve(hankel, [-samples[i+n] for i in range(n)]) + [1]
        assert all(sum(c * b**i for i, c in enumerate(coefficients)) == 0 for b in terms)
        recovered[i, j] = min(terms, key=abs)

    assert recovered["a", "b"] == F(-1, 4)
    assert recovered["a", "c"] == F(1, 2)
    assert recovered["c", "e"] == F(1, 4)
    assert recovered["d", "e"] == F(1, 16)

    def cluster(group):
        if len(group) == 1:
            return group[0]
        peak = max(abs(recovered[i, j]) for i, j in combinations(group, 2))
        a = tuple(x for x in group if x == group[0] or abs(recovered[group[0], x]) < peak)
        b = tuple(x for x in group if x not in a)
        return cluster(a), cluster(b)
    assert cluster(tuple(tree_paths)) == (("a", "b"), ("c", ("d", "e")))

    # A unit of length has attenuation 9/10.
    short_factor = F(9, 10)
    long_units = 200
    length = {i: long_units if i in [1, 2, 3, 10] else 1 for i in range(1, 13)}
    # Paths from b to a, c, d respectively, for each source displayed tree.
    path_rows = [
        [[12, 6, 7], [7, 8, 9, 10, 2, 1, 12], [5, 7, 8, 3, 2, 1, 12]],
        [[7, 6, 1, 2, 10, 11], [7, 8, 9, 11], [5, 7, 8, 3, 10, 11]],
        [[7, 6, 1, 2, 3, 4], [7, 8, 9, 10, 3, 4], [5, 7, 8, 4]],
    ]
    correlation = [
        [short_factor**sum(length[i] for i in path) for path in paths_for_row]
        for paths_for_row in path_rows
    ]
    assert all(row[i] > sum(v for j, v in enumerate(row) if i != j) for i, row in enumerate(correlation))
    print("Exact lag spectra and a separated-length quartet fixture pass.")
    chains.test_hierarchies()
    network.main()
    sites.main()


def pair_exact(a, b, lag):
    first = {v: (p, rho, side) for v, p, rho, side in a}
    second = {v: (p, rho, side) for v, p, rho, side in b}
    value = F(1)
    for v in first.keys() | second.keys():
        if v in first and v in second:
            p, rho, side = first[v]
            q, _, other = second[v]
            value *= p * (q + rho**lag * ((side == other) - q))
        else:
            value *= (first[v] if v in first else second[v])[0]
    return value


if __name__ == "__main__":
    main()
