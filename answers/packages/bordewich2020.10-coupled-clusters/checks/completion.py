"""Enumerate the possible completions of sparse-deficit pivots and pack the uncovered rows."""

from itertools import combinations

from components import laminar, reduce_anchors, solve


def key(row):
    return tuple(sorted(tuple(sorted(cluster)) for cluster in row))


def refinements(taxa, row):
    """Binary refinements generated only from children of unresolved nodes."""
    n = len(taxa)
    if n == 1:
        return {frozenset()}
    nodes = row | {taxa} | {frozenset({x}) for x in taxa}
    extras = set()
    deficit = n - 2 - len(row)
    arity_sum = 0
    for c in row | {taxa}:
        parts = [a for a in nodes if a < c and not any(a < b < c for b in nodes)]
        assert 2 <= len(parts) <= deficit + 2 and frozenset().union(*parts) == c
        arity_sum += len(parts) - 2
        for size in range(2, len(parts)):
            extras.update(frozenset().union(*sub) for sub in combinations(parts, size))
    assert arity_sum == deficit
    assert not extras.intersection(row)
    assert len(extras) <= deficit * 2 ** (deficit + 2)
    return {
        row.union(chosen)
        for chosen in combinations(extras, deficit)
        if all(laminar(a, b) for a, b in combinations(row.union(chosen), 2))
    }


def needs_capacity(taxa, pivots, k):
    """Test whether every binary cover of the specified rows has size at least 2^k-1."""
    if k == 0:
        return True
    if 2**k - 1 > len(pivots):
        return False
    options = {t: refinements(taxa, t) for t in pivots}

    def cover(rows, slots):
        if not rows:
            return True
        if not slots:
            return False
        t = min(rows, key=lambda r: (len(options[r]), key(r)))
        return any(
            cover({v for v in rows if not v <= b}, slots - 1) for b in options[t]
        )

    return not cover(pivots, 2**k - 2)


def branches(taxa, profile, pivots, k):
    """Yield packed instances. The capacity promise is required for each unresolved branch."""
    if not set(pivots) <= set(profile):
        raise ValueError("Each pivot must occur in the profile")
    goal = max(0, len(taxa) - 2)

    def visit(rows):
        full = {row for row in rows if len(row) == goal}
        if len(full) >= 2**k - 1:
            packed = reduce_anchors(taxa, rows, k)
            if packed is not None:
                yield frozenset(packed)
            return
        choices = [t for t in pivots if not any(t <= b for b in full)]
        if not choices:
            raise ValueError("The binary-cover promise fails")
        pivot = min(choices, key=lambda t: (-len(t), key(t)))
        for u in sorted(refinements(taxa, pivot), key=key):
            assert u not in full
            yield from visit(rows | {u})

    yield from visit(frozenset(profile))


def solve_pivots(taxa, profile, pivots, k):
    """Exact solver for the pivot promise using exhaustive template search at the leaves."""
    if not needs_capacity(taxa, pivots, k):
        raise ValueError("The binary-cover promise fails")
    solutions = (solve(taxa, p, k) for p in branches(taxa, profile, pivots, k))
    return min(
        (w for w in solutions if w is not None),
        key=lambda w: len(w[2]) - len(w[1]) + 1,
        default=None,
    )
