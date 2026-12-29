"""Split recovery from distinct up-down distances on a finite taxon set.

Pass a symmetric nonempty support at each unordered pair, keyed by frozenset.
Exact arithmetic is recommended. Both routines return unordered splits with
nonempty sides, including pendant splits.
"""

from bisect import bisect_left
from functools import lru_cache
from itertools import combinations


def prepare(labels, supports, error):
    labels = tuple(labels)
    if error < 0 or len(set(labels)) != len(labels):
        raise ValueError("Labels must be distinct and the error bound nonnegative")
    data = {
        frozenset(pair): sorted(set(supports[frozenset(pair)])) for pair in combinations(labels, 2)
    }
    if not all(data.values()):
        raise ValueError("Every distinct pair needs a nonempty support")
    return labels, frozenset(labels), lambda a, b: data[frozenset((a, b))]


def candidates(pool, anchor, precedes):
    others = pool - {anchor}
    scores = {i: sum(precedes(i, j) for j in others if j != i) for i in others}
    for threshold in range(len(pool)):
        yield frozenset([anchor] + [i for i in others if scores[i] >= threshold])


def balance_splits(labels, supports, error=0):
    """Use a fixed anchor and the directed sumset comparison at tolerance 4e."""
    labels, universe, data = prepare(labels, supports, error)
    if len(labels) < 2:
        return set()
    anchor = labels[0]
    tol = 4 * error

    @lru_cache(None)
    def compare(a, b, c, d):
        other = sorted({u + w for u in data(a, d) for w in data(b, c)})
        for x in data(a, c):
            for y in data(b, d):
                k = bisect_left(other, x + y - tol)
                if k == len(other) or other[k] > x + y + tol:
                    return False
        return True

    def accepts(left):
        for a, b in combinations(left, 2):
            for c, d in combinations(universe - left, 2):
                if not (compare(a, b, c, d) and compare(a, b, d, c)):
                    return False
        return True

    tested = set()
    for b in labels[1:]:
        tested.update(candidates(universe - {b}, anchor, lambda i, j, b=b: compare(anchor, i, j, b)))
    return {frozenset([left, universe - left]) for left in tested if accepts(left)}


def clock_splits(labels, supports, error=0):
    """Use upper within-side and lower cross-side distances at tolerance 2e."""
    labels, universe, data = prepare(labels, supports, error)
    result = set()
    for anchor in labels:

        def precedes(i, j, anchor=anchor):
            return data(anchor, i)[-1] < data(anchor, j)[0]

        for left in candidates(universe, anchor, precedes):
            right = universe - left
            if not right:
                continue
            if len(left) > 1:
                upper = max(data(i, j)[-1] for i, j in combinations(left, 2))
                lower = min(data(i, j)[0] for i in left for j in right)
                if upper + 2 * error >= lower:
                    continue
            result.add(frozenset([left, right]))
    return result
