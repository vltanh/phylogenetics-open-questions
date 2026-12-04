"""Exact finite-state checks for the likelihood identities in the note."""
from fractions import Fraction
from itertools import combinations, product
from math import prod

STATES = range(20)
PRIOR = tuple(range(1, 21))


def kernel(edge):
    """Integer entries with a common row total; the row-normalized matrix is stochastic."""
    return tuple(tuple(1 + (a + b + edge) % 20 + edge * (b == (a + edge) % 20)
                       for b in STATES) for a in STATES)


def pruning(node, masks, matrices):
    if isinstance(node, int):
        return tuple(int(state in masks[node]) for state in STATES)
    weights = [1] * 20
    for index, child in node:
        below = pruning(child, masks, matrices)
        for a, row in enumerate(matrices[index]):
            weights[a] *= sum(p * w for p, w in zip(row, below))
    return weights


def direct_quartet(masks, matrices, order):
    """Enumerate both internal states and every permitted tuple of leaf states."""
    total = 0
    for observed in product(*(masks[taxon] for taxon in order)):
        x, y, z, w = observed
        for i, j in product(STATES, repeat=2):
            total += (PRIOR[i] * matrices[0][i][x] * matrices[1][i][y]
                      * matrices[4][i][j] * matrices[2][j][z] * matrices[3][j][w])
    return total


def main():
    matrices = [kernel(k) for k in range(1, 6)]
    totals = [sum(matrix[0]) for matrix in matrices]
    assert all(all(sum(row) == d for row in matrix) for matrix, d in zip(matrices, totals))
    denominator = sum(PRIOR) * prod(totals)
    quartet = lambda a, b, c, d: ((0, a), (1, b), (4, ((2, c), (3, d))))
    cases = [tuple(((start + step * j) % 20,) for j in range(4))
             for start in STATES for step in (1, 3)]
    cases += [((0, 1), (2, 3), (4, 5), (6, 7)), ((0,), (0,), (0,), (0,)), ((), (1,), (2,), (3,))]
    direct_by_tree, pruned_by_tree = [], []
    orders = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]
    for order in orders:
        tree = quartet(*order)
        explicit, dynamic = [], []
        for masks in cases:
            direct = direct_quartet(masks, matrices, order)
            pruned = sum(p * w for p, w in zip(PRIOR, pruning(tree, masks, matrices)))
            assert 0 <= direct == pruned <= denominator
            explicit.append(Fraction(direct, denominator))
            dynamic.append(Fraction(pruned, denominator))
        assert sum(p * w for p, w in zip(PRIOR, pruning(tree, [STATES] * 4, matrices))) == denominator
        direct_by_tree.append(explicit)
        pruned_by_tree.append(dynamic)

    for sites in combinations(range(len(cases)), 2):
        def best(scores):
            values = [prod(one_tree[j] for j in sites) for one_tree in scores]
            return {i for i, value in enumerate(values) if value == max(values)}
        assert best(direct_by_tree) == best(pruned_by_tree)

    masks = [(0,), (1, 2), (3,), (4,)]
    subtree = ((2, 2), (3, 3))
    reference = pruning(subtree, masks, matrices)
    for x, y in product(STATES, repeat=2):
        assert pruning(subtree, [(x,), (y,), masks[2], masks[3]], matrices) == reference
    print(f"{len(orders) * len(cases)} quartet site comparisons, 3 normalization checks, "
          f"{len(list(combinations(cases, 2)))} maximizer-set comparisons, 400 subtree repeat checks")


if __name__ == "__main__":
    main()
