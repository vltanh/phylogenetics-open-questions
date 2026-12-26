"""Direct quartet scoring, sorted initialization and last-cut checks for Example 11."""

from itertools import combinations
from math import comb, prod

TREE = (
    ((((0, 1), (2, 3)), ((4, 5), (6, 7))),
     (((8, 9), (10, 11)), ((12, 13), (14, (15, 16))))),
    ((((17, 18), (19, 20)), ((21, 22), (23, 24))),
     (((25, 26), (27, 28)), ((29, 30), (31, (32, 33))))),
)
MASS = (6, 6, 1, 1, 6, 6, 1, 1, 6, 6, 1, 3, 1, 1, 1, 3, 2,
        1, 4, 1, 1, 1, 5, 4, 1, 1, 1, 1, 1, 4, 3, 6, 1, 6)
MOVES = (28, 27, 26, 25, 32, 20, 19, 17, 24, 18, 22, 23, 21, 3, 2, 6, 7,
         13, 12, 14, 10, 16, 15, 11, 9, 8, 33, 31, 29, 30, 0, 1, 4, 5)
NAMES = range(len(MASS))
FULL = (1 << len(MASS)) - 1
START = sum(1 << x for x in NAMES if x < 8 or x >= 25)
SEED = {0, 1, 8, 9}


def quartet_table():
    edges = set()

    def visit(t):
        if isinstance(t, int):
            return 1 << t
        left, right = visit(t[0]), visit(t[1])
        assert left & right == 0
        edges.update((left, right, FULL ^ left, FULL ^ right))
        return left | right

    assert visit(TREE) == FULL
    assert START not in edges
    records = []
    for leaves in combinations(NAMES, 4):
        support = sum(1 << i for i in leaves)
        pairs = {edge & support for edge in edges if (edge & support).bit_count() == 2}
        assert len(pairs) == 2 and sum(pairs) == support
        records.append((support, pairs, prod(MASS[i] for i in leaves)))
    return records


def initialize(records):
    """Prioritize designated supports within their frequency classes."""
    first = sum(1 << x for x in SEED)
    targets = {first: (0, 1)}
    for x in set(NAMES) - SEED:
        left = bool(START & (1 << x))
        triple = (0, 8, 9) if left else (0, 1, 8)
        mask = (1 << x) | sum(1 << i for i in triple)
        targets[mask] = (x, 0 if left else 8)
    ordered = sorted(records, key=lambda r: (-r[2], r[0] != first, r[0] not in targets))
    assert ordered[0][0] == first
    assignment = {0: True, 1: True, 8: False, 9: False}
    for mask, pairs, _ in ordered:
        unseen = [i for i in NAMES if mask & (1 << i) and i not in assignment]
        if mask == first:
            assert ((1 << 0) | (1 << 1)) in pairs
        elif unseen:
            x, mate = targets[mask]
            assert unseen == [x] and ((1 << x) | (1 << mate)) in pairs
            assignment[x] = assignment[mate]
    assert len(assignment) == len(MASS)
    return sum(1 << x for x in NAMES if assignment[x])


def rank(records, side):
    satisfied = violated = 0
    for support, pairs, weight in records:
        intersection = side & support
        if intersection in pairs:
            satisfied += weight
        elif intersection.bit_count() == 2:
            violated += weight
    return satisfied - violated, satisfied


def check():
    assert sum(MASS) == 94 and min(MASS) > 0
    records = quartet_table()
    side = initialize(records)
    assert side == START
    initial = rank(records, side)
    assert initial == (403446, 693750)
    print("initial rank", *initial)
    free = set(NAMES)
    for x in MOVES:
        feasible = {y: side ^ (1 << y) for y in free
                    if 2 <= (side ^ (1 << y)).bit_count() <= len(MASS) - 2}
        ranks = {y: rank(records, cut) for y, cut in feasible.items()}
        assert ranks[x] == max(ranks.values()) and ranks[x][0] <= initial[0]
        print("move", x, *ranks[x])
        free.remove(x)
        side = feasible[x]
    assert not free and side == FULL ^ START
    assert rank(records, side) == initial
    for d in NAMES:
        if MASS[d] < 2:
            continue
        for x in NAMES:
            if x == d:
                continue
            value = rank(records, (1 << d) | (1 << x))[0]
            bound = MASS[x] * (sum(MASS) - MASS[d] - MASS[x]) * comb(MASS[d], 2)
            if value > bound:
                print("excluded dummy, witness, score, ceiling", d, x, value, bound)
                break
        else:
            raise AssertionError(f"Last dummy {d} passes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the certificate.")
    check()
