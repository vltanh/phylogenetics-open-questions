"""Certificate checks on ordered component messages in a shared state order."""

from itertools import accumulate, combinations, combinations_with_replacement, product
from fractions import Fraction


def prefix(message):
    return tuple(accumulate(message))


def ordered(message):
    return len(message) == 4 and message[0] >= message[1] >= message[2] >= message[3] >= 0


def representative(table):
    """Return a feasible winner for all decreasing contexts, or None."""
    if not table or not all(map(ordered, table)):
        return None
    u = max(table, key=lambda v: sum(prefix(v)))
    bound = prefix(u)
    if all(all(x <= y for x, y in zip(prefix(v), bound)) for v in table):
        return u
    return None


def jc_join(f, g):
    products = [x*y for x, y in zip(f, g)]
    return tuple((4*x+sum(products)) * Fraction(1, 8) for x in products)


def score(c, f):
    return sum(x*y for x, y in zip(c, f))


if __name__ == "__main__":
    vectors = [v[::-1] for v in combinations_with_replacement(range(4), 4)]
    passed = []
    for pair in combinations(vectors, 2):
        winner = representative(pair)
        possible = [f for f in pair if all(score(c, f) == max(score(c, g) for g in pair)
                                           for c in vectors)]
        assert (winner in possible) if possible else (winner is None)
        if winner is not None:
            passed.append((pair, winner))
    assert representative([(3, 0, 0, 0), (2, 2, 0, 0)]) is None
    assert representative([(1, 2, 0, 0)]) is None
    for (left, u), (right, v) in product(passed[::13], passed[::11]):
        full = [jc_join(f, g) for f in left for g in right]
        assert representative(full) == jc_join(u, v)
    print("Ordered-context scans and heterogeneous component joins passed.")
