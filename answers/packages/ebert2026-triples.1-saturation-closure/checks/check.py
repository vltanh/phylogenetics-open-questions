"""Literal order exploration and a batched positive-rule implementation, for small examples."""
from functools import cache
from itertools import combinations, product
from random import Random
from saturate import saturate


def triples(n):
    for x, y, z in combinations(range(n), 3):
        yield x, y, z
        yield x, z, y
        yield y, z, x


def pairs(t):
    x, y, z = t
    return tuple(frozenset(p) for p in ((x, y), (x, z), (y, z)))


def edges(t):
    a, b, c = pairs(t)
    premise = frozenset(((a, b), (a, c), (b, c), (c, b)))
    head = frozenset(((b, a), (c, a)))
    return premise, head


def seed(required):
    return frozenset((a, p) for t in required for a, b, c in [pairs(t)] for p in (b, c))


@cache
def close(n, relation):
    """Source §3: diagonal, transitivity and cross-consistency, iterated to stability."""
    support = {pair for comparison in relation for pair in comparison}
    support.update(frozenset([i]) for i in range(n))
    current = set(relation) | {(p, p) for p in support}
    while True:
        old = frozenset(current)
        # All p with both ends below q are found by two witnesses in this column.
        for q in support:
            predecessors = {p for p in support if (p, q) in old}
            leaves = frozenset().union(*predecessors)
            current.update((p, q) for p in support if p <= leaves)
            current.update((p, q) for p, r in old if r in predecessors)
        if current == old:
            return old


def sequential(n, required, forbidden):
    """All literal runs of Definition 5.11, collapsed only at identical states."""
    constraints = [edges(t) for t in forbidden]

    @cache
    def explore(state):
        moves = [close(n, state | h) for p, h in constraints if state & (p | h) == p]
        if not moves:
            return {(state, 0)}
        return {(end, length + 1) for child in moves for end, length in explore(child)}

    return explore(close(n, seed(required)))


def parallel(n, required, forbidden):
    """Positive-premise algorithm. Implements structural closure by a separate literal loop."""
    initial = seed(required)
    support = {p for row in initial for p in row} | {frozenset([i]) for i in range(n)}
    current = set(initial) | {(p, p) for p in support}
    constraints = [edges(t) for t in forbidden]
    while True:
        old = frozenset(current)
        for u, v in old:
            for w, z in old:
                if v == w:
                    current.add((u, z))
                if v == z:
                    for a, b in product(u, w):
                        pair = frozenset([a, b])
                        if pair in support:
                            current.add((pair, v))
        for premise, head in constraints:
            if premise <= old:
                current.update(head)
        if current == old:
            return old


def main():
    rng = Random(20261201)
    checked = 0
    branching = 0
    unequal = 0

    def check(n, r, f):
        nonlocal checked, branching, unequal
        outcomes = sequential(n, r, f)
        expected = parallel(n, r, f)
        assert saturate(n, r, f) == expected
        assert {state for state, _ in outcomes} == {expected}
        checked += 1
        start = close(n, seed(r))
        branching += sum(start & (p | h) == p for p, h in map(edges, f)) > 1
        unequal += len({length for _, length in outcomes}) > 1

    small = list(triples(3))
    for mask in range(8):
        for bits in range(8):
            check(3, [t for i, t in enumerate(small) if mask >> i & 1],
                  [t for i, t in enumerate(small) if bits >> i & 1])
    for n, trials in [(4, 240), (5, 100)]:
        ts = list(triples(n))
        for _ in range(trials):
            r = rng.sample(ts, rng.randrange(1, min(7, len(ts))))
            f = rng.sample(ts, rng.randrange(1, len(ts) + 1))
            check(n, r, f)
    assert branching > 0 and unequal > 0
    print(f"{checked} instances; {branching} initially branching; {unequal} with unequal run lengths.")


if __name__ == "__main__":
    main()
