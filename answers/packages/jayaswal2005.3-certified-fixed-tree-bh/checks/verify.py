"""Verify exact caps, tree search, and the strict local-optimum example."""
from fractions import Fraction as F
from itertools import product
from math import prod

from search import Problem, capped_likelihood, certify, row_max


def pivot_binary(data, pivot):
    all_states = tuple(product(range(2), repeat=3))
    root = tuple(sum(w for s, w in data.items() if s[pivot] == i) for i in range(2))
    rows = tuple(
        tuple(tuple(sum(w for s, w in data.items() if s[pivot] == i and s[j] == r)
                    / root[i] for r in range(2)) for i in range(2))
        for j in range(3)
    )
    probs = {s: sum(root[h]*prod(rows[i][h][b] for i, b in enumerate(s))
                    for h in range(2)) for s in all_states}
    derivatives = []
    for a, b in ((0, 1), (1, 0)):
        derivative = sum(
            w * root[a] * prod(rows[j][a][s[j]] for j in range(3) if j != pivot)
            * ((s[pivot] == b) - (s[pivot] == a)) / probs[s]
            for s, w in data.items()
        )
        derivatives.append(derivative)
    return root, rows, derivatives


def embed(pivot):
    root, rows, _ = pivot
    return (
        tuple(p/2 for _ in range(2) for p in root),
        *(tuple(rows[i][h][j % 2] if j//2 == group else F(0) for j in range(4))
          for i, group, h in product(range(3), range(2), range(2)))
    )


def check_caps():
    assert capped_likelihood([F(1), F(1)], [1, 2]) == F(4, 27)
    assert capped_likelihood([F(1, 5), F(1), F(1)], [2, 2, 2]) == F(16, 15625)
    assert capped_likelihood([F(1, 5), F(1, 2)], [1, 1]) == F(1, 10)
    lower, upper = (F(1, 10), F(1, 5), F(1, 5)), (F(2, 5), F(1, 2), F(1, 2))
    cell = (lower, upper)
    values = (F(2, 3), F(3, 4), F(1, 5))
    grid = (tuple(F(x, 10) for x in c) for c in product(range(11), repeat=3)
            if sum(c) == 10)
    brute = max(sum(a*v for a, v in zip(row, values)) for row in grid
                if all(lo <= x <= hi for lo, x, hi in zip(lower, row, upper)))
    assert row_max(cell, values) == brute


def check_pivots():
    alpha, beta, gamma = F(1, 4), F(1, 6), F(1, 12)
    f = {}
    for s in product(range(2), repeat=3):
        a, b, c = (2*x-1 for x in s)
        f[s] = (1+alpha*a*b+beta*a*c-gamma*b*c)/8
    fits = [pivot_binary(f, i) for i in range(3)]
    assert all(d < 0 for fit in fits for d in fit[2])
    four = tuple((tuple(2*block+b for b in s), int(96*w))
                 for block in range(2) for s, w in f.items())
    star = Problem(4, 3, [(3, 0), (3, 1), (3, 2)], [0, 1, 2], four)
    likelihoods = [star.likelihood(embed(fit)) for fit in fits]
    assert likelihoods[0] > likelihoods[1] > likelihoods[2]
    perm = (2, 0, 3, 1)
    original = embed(fits[0])
    relabelled = (tuple(original[0][i] for i in perm),
                  *(original[1+4*e+i] for e in range(3) for i in perm))
    assert star.likelihood(relabelled) == likelihoods[0]
    return f, fits


def check_search(binary, fits):
    problem = Problem(2, 3, [(3, 0), (3, 1), (3, 2)], [0, 1, 2],
                      [(s, int(96*w)) for s, w in binary.items()])
    root, matrices, _ = fits[0]
    seed = (root, *(row for matrix in matrices for row in matrix))
    _, lo, hi, splits = certify(problem, F(1, 1000), seed, max_boxes=32)
    assert splits > 0 and lo <= hi
    assert lo >= problem.likelihood(seed)

    # The two-leaf unrestricted model can realize its empirical distribution.
    data = [((0, 0), 2), ((0, 1), 1), ((1, 0), 5), ((1, 1), 7)]
    pair = Problem(2, 0, [(0, 1)], [0, 1], data)
    empirical = ((F(1, 5), F(4, 5)), (F(2, 3), F(1, 3)), (F(5, 12), F(7, 12)))
    _, lo_exact, hi_exact, _ = certify(pair, 0, seed=empirical)
    assert lo_exact == hi_exact == prod(F(n, 15)**n for _, n in data)
    repeated = [((0, 0), 1), *data[1:], ((0, 0), 1)]
    split_counts = Problem(2, 0, [(0, 1)], [0, 1], repeated)
    assert certify(split_counts, 0, seed=empirical)[1:3] == (lo_exact, hi_exact)
    return splits


def check_pattern_pruning():
    row = ((F(1, 3), F(1, 4)), (F(3, 4), F(2, 3)))
    cell = (row,)*5
    tree = Problem(2, 2, [(2, 0), (2, 1)], [0, 1], [((0, 1), 1)])
    normalized, low, high = tree.relaxation(cell)
    options = ((F(1, 3), F(2, 3)), (F(3, 4), F(1, 4)))
    attained = max(tree.likelihood(rows) for rows in product(options, repeat=5))
    assert attained == high and low == tree.likelihood(normalized)


if __name__ == "__main__":
    check_caps()
    check_pattern_pruning()
    binary, fits = check_pivots()
    splits = check_search(binary, fits)
    print(f"Verified rational caps, strict inward derivatives, four-state likelihood ordering,"
          f" relabelling, {splits} tripod splits and a globally certified two-leaf fit.")
