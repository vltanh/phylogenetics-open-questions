from fractions import Fraction as F
from itertools import combinations


TAXA = range(6)
PAIRS = tuple(combinations(TAXA, 2))
PENDANTS = tuple(1 << leaf for leaf in TAXA)
ALL_TAXA = sum(PENDANTS)
TRUE = (18, 19, 27)
TRUE_LENGTHS = (1, 1, 2)
START = (5, 7, 24)
WEIGHTS = (300, 500, 1, 1, 200, 1, 500, 250, 1, 1, 400, 30, 175, 500, 5)


def crosses(mask, a, b):
    return bool(mask & (1 << a)) != bool(mask & (1 << b))


def true_distance(a, b):
    return 20 + sum(length for mask, length in zip(TRUE, TRUE_LENGTHS) if crosses(mask, a, b))


def design(splits):
    return [[int(crosses(mask, a, b)) for mask in (*splits, *PENDANTS)] for a, b in PAIRS]


def solve(matrix, rhs):
    rows = [[*row, y] for row, y in zip(matrix, rhs)]
    for i in range(len(rows)):
        j = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[j], rows[i] = rows[i], rows[j]
        pivot = rows[i][i]
        rows[i] = [x / pivot for x in rows[i]]
        for j, row in enumerate(rows):
            if j != i:
                rows[j] = [x - row[i] * y for x, y in zip(row, rows[i])]
    return [row[-1] for row in rows]


def fit(splits):
    """Find and certify an exact fit by its nonnegative normal equations."""
    rows = design(splits)
    d = tuple(true_distance(*pair) for pair in PAIRS)
    gram = [[F(sum(w * row[i] * row[j] for w, row in zip(WEIGHTS, rows)))
             for j in range(9)] for i in range(9)]
    rhs = [F(sum(w * row[i] * y for w, row, y in zip(WEIGHTS, rows, d)))
           for i in range(9)]
    for count in range(3, -1, -1):
        for internal in combinations(range(3), count):
            active = (*internal, *range(3, 9))
            lengths = solve([[gram[i][j] for j in active] for i in active],
                            [rhs[i] for i in active])
            if min(lengths) < 0:
                continue
            gradient = [sum(gram[i][j] * x for x, j in zip(lengths, active)) - rhs[i]
                        for i in range(9)]
            assert all(gradient[i] == 0 for i in active)
            if any(gradient[i] < 0 for i in range(9) if i not in active):
                continue
            residuals = [sum(x * row[e] for x, e in zip(lengths, active)) - y
                         for row, y in zip(rows, d)]
            cost = sum(w * r ** 2 for w, r in zip(WEIGHTS, residuals))
            return cost, internal
    raise AssertionError("none of the fits satisfies the optimality conditions")


def compatible(a, b):
    """Both masks describe the side of the split excluding outgroup 5."""
    return a & b in (0, a, b)


def all_topologies():
    candidates = [mask for mask in range(1, 31) if 2 <= mask.bit_count() <= 4]
    return [splits for splits in combinations(candidates, 3)
            if all(compatible(a, b) for a, b in combinations(splits, 2))]


def restricted_splits(splits, leaves):
    """Canonical nontrivial splits after restriction and degree-two suppression."""
    restricted = set()
    for mask in splits:
        left = mask & leaves
        right = leaves ^ left
        if min(left.bit_count(), right.bit_count()) >= 2:
            restricted.add(min(left, right))
    return restricted


def tbr_neighbor(splits, other):
    if splits == other:
        return False
    for cut in (*PENDANTS, *sorted(set(splits) & set(other))):
        complement = ALL_TAXA ^ cut
        if all(restricted_splits(splits, side) == restricted_splits(other, side)
               for side in (cut, complement)):
            return True
    return False


def check():
    topologies = all_topologies()
    assert len(topologies) == 105
    neighbors = [t for t in topologies if tbr_neighbor(START, t)]
    assert len(neighbors) == 34
    start, active = fit(START)
    assert len(active) == 3
    assert fit(TRUE)[0] == 0
    assert TRUE not in neighbors
    costs = [(fit(t)[0], t) for t in neighbors]
    best, best_tree = min(costs)
    assert start == F(48231005201573500, 184182684435983) < 262
    assert best_tree == (5, 7, 15)
    assert best == F(7885746592899761800, 15170664245794991) > 519
    print("TBR-stable tree", START, start, float(start))
    print("Best TBR neighbor", best_tree, best, float(best))
    print("Strict gap across 34 TBR neighbors", best - start)
    return start, best, best_tree


if __name__ == "__main__":
    check()
