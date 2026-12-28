"""Profiles separating binary coverage from anchor count and incidence width."""

from itertools import combinations


def cherries():
    """A conflicting family on four taxa with a common switching relaxation."""
    return [
        frozenset({frozenset((0, 1)), frozenset((0, 1, 2))}),
        frozenset({frozenset((0, 3)), frozenset((1, 2))}),
        frozenset({frozenset((1, 2)), frozenset((0, 1, 2))}),
    ]


def fans(m):
    """Rank-two profiles with unbounded incidence width and no complete input row."""
    if m < 4:
        raise ValueError("require m at least four")
    x, a, b, c = 0, 1, 2, 3
    taxa = frozenset(range(m + 4))
    spine = [frozenset(range(4, j + 4)) for j in range(2, m + 1)]
    shared = frozenset(spine + [frozenset({a, b, c, x})])
    pivots = {shared | {frozenset({x, v})} for v in (a, b, c)}
    missing = frozenset({a, b, x})
    rows = pivots | {frozenset({missing, e, f}) for e, f in combinations(spine, 2)}

    # The second merge chooses the first merge or the pendant arc at c.
    fresh = iter(range(m + 4, 3 * m + 30))
    root, upper, pair, pa, pb, pc, merge, second = (next(fresh) for _ in range(8))
    arcs = {
        (root, upper),
        (upper, pair),
        (upper, pc),
        (pair, pa),
        (pair, pb),
        (pa, a),
        (pb, b),
        (pc, c),
        (pa, merge),
        (pb, merge),
        (merge, second),
        (pc, second),
        (second, x),
    }
    chain = 4
    for y in range(5, m + 4):
        parent = next(fresh)
        arcs.update(((parent, chain), (parent, y)))
        chain = parent
    arcs.add((root, chain))
    vertices = taxa | {v for e in arcs for v in e}
    return taxa, rows, pivots, (root, vertices, arcs)
