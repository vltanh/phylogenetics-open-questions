"""Temporal tree-child display by a search parameterized by reticulation rank.

The public solver uses chart, sweep and optimal_plan. The exhaustive picking
and refinement routines support independent checks on small profiles.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def restrict(taxa, profile, x):
    n = len(taxa) - 1
    return frozenset(
        frozenset(d for c in row if 1 < len(d := c - {x}) < n)
        for row in profile
    )


def siblings(taxa, row, x):
    return frozenset(y for y in taxa - {x}
                     if all((x in c) == (y in c) for c in row))


def row_key(row):
    return tuple(sorted(tuple(sorted(c)) for c in row))


def shared(taxa, profile):
    signatures = {}
    clusters = frozenset().union(*profile)
    for x in sorted(taxa, reverse=True):
        signature = frozenset(c for c in clusters if x in c)
        if signature in signatures:
            yield x, signatures[signature]
        signatures[signature] = x


def forced(taxa, profile):
    """Retain poset covers with unique outgoing and incoming incidence."""
    clusters = frozenset().union(*profile)
    sig = {x: frozenset(c for c in clusters if x in c) for x in taxa}
    above = {x: {y for y in taxa if sig[x] < sig[y]} for x in taxa}
    edges = {(x, y) for x, group in above.items() for y in group
             if not any(y in above[z] for z in group)}
    out = Counter(x for x, _ in edges)
    inc = Counter(y for _, y in edges)
    return {(x, y) for x, y in edges if out[x] == inc[y] == 1}


def separate(profile, edges):
    edges = set(edges)
    clusters = frozenset().union(*profile)
    while True:
        clash = min(((a, b) for a, b in combinations(sorted(edges), 2)
                     if any(a[0] not in c and a[1] in c and
                            b[0] not in c and b[1] in c for c in clusters)),
                    default=None)
        if clash is None:
            return edges
        edges.difference_update(clash)


def chains(taxa, edges):
    succ = dict(edges)
    result = []
    for a in sorted(taxa - set(succ.values())):
        chain = [a]
        while chain[-1] in succ:
            chain.append(succ[chain[-1]])
        result.append(tuple(chain))
    return tuple(result)


def obstructions(profile, sides):
    """Yield intervals failing the nested-cluster condition."""
    pairs = [(c, d) for row in profile for c in row for d in row if d < c]
    for chain in sides:
        for c, d in pairs:
            if chain[0] in c or chain[-1] not in d:
                continue
            # On a chain, c and d are suffixes. The shortest possible
            # interval crosses into c and ends at the first label in d.
            i = next(j for j, x in enumerate(chain) if x in c)
            b = next(j for j, x in enumerate(chain) if x in d)
            if not (c - d).issubset(chain[i:b]):
                for a in chain[:i]:
                    yield a, chain[b]


def chart(taxa, profile):
    """Form ordered sides from a profile with no shared pair."""
    edges = separate(profile, forced(taxa, profile))
    clusters = frozenset().union(*profile)
    level = {x: sum(x in c for c in clusters) for x in taxa}

    def dirty_key(interval):
        a, b = interval
        return level[b], b * b + a if a < b else a * a + a + b

    while True:
        sides = chains(taxa, edges)
        bad = min(obstructions(profile, sides), key=dirty_key, default=None)
        if bad is None:
            return sides
        edges = {e for e in edges if e[1] != bad[1]}


def near_ends(sides, budget):
    return sorted({x for c in sides for x in c[:budget + 1] + c[-budget - 1:]})


def pieces(sides, x):
    for a in sides:
        if x not in a:
            yield a
            continue
        i = a.index(x)
        if i:
            yield a[:i]
        if i + 1 < len(a):
            yield a[i + 1:]


def sweep(allowed, fixed, variables):
    """Advance the unique variable capable of reaching an uncovered row."""
    pos = [0] * len(variables)
    for _ in range(1 + sum(map(len, variables))):
        chosen = fixed.union(a[i] for a, i in zip(variables, pos))
        row = next((u for u in allowed if u.isdisjoint(chosen)), None)
        if row is None:
            return tuple(sorted(chosen))
        gain = None
        for i, a in enumerate(variables):
            j = next((j for j in range(pos[i] + 1, len(a)) if a[j] in row), None)
            if j is not None:
                assert gain is None
                gain = i, j
        if gain is None:
            return None
        i, j = gain
        pos[i] = j
    raise AssertionError("Sweep potential exhausted")


def minimum_cover(taxa, profile, sides, x, cap):
    allowed = [siblings(taxa, t, x) for t in sorted(profile, key=row_key)]
    if not all(allowed):
        return None
    parts = tuple(pieces(sides, x))
    for size in range(1, min(cap, len(taxa) - 1) + 1):
        best = None
        for pairs in range(size // 2 + 1):
            for double in combinations([a for a in parts if len(a) > 1], pairs):
                fixed = frozenset(y for a in double for y in (a[0], a[-1]))
                pool = [a for a in parts if a not in double]
                for variables in combinations(pool, size - 2 * pairs):
                    result = sweep(allowed, fixed, variables)
                    if result is not None and (best is None or result < best):
                        best = result
        if best is not None:
            return best
    return None


def attempts(taxa, profile, budget, binary):
    pair = min(shared(taxa, profile), default=None)
    if pair is not None:
        yield pair[0], (pair[1],)
        return
    if not budget:
        return
    sides = chart(taxa, profile)
    if len(sides) > 5 * budget + 5 * (5 * budget)**2:
        return
    cap = min(2, budget + 1) if binary else budget + 1
    for x in near_ends(sides, budget):
        donors = minimum_cover(taxa, profile, sides, x, cap)
        if donors is not None:
            yield x, donors


def optimal_plan(taxa, profile, k, binary):
    """Iterative deepening in rank with an explicit depth-first stack."""
    for budget in range(k + 1):
        pending = [(taxa, profile, budget, ())]
        while pending:
            labels, rows, balance, plan = pending.pop()
            if len(labels) == 1:
                return plan
            for x, donors in attempts(labels, rows, balance, binary):
                pending.append((labels - {x}, restrict(labels, rows, x),
                                balance + 1 - len(donors), plan + ((x, donors),)))
    return None


def build_network(taxa, moves):
    """Invert a picking sequence, assigning equal times along reticulation arcs."""
    root = next(iter(taxa - {x for x, _ in moves}))
    arcs = set()
    fresh = max(taxa) + 1
    times = {}
    for stage, (x, donors) in enumerate(reversed(moves), 1):
        points = []
        for y in donors:
            q = fresh
            fresh += 1
            times[q] = stage
            if root == y:
                root = q
            else:
                parent = next(p for p, v in arcs if v == y)
                arcs.remove((parent, y))
                arcs.add((parent, q))
            arcs.add((q, y))
            points.append(q)
        if len(points) == 1:
            arcs.add((points[0], x))
        else:
            r = fresh
            fresh += 1
            times[r] = stage
            arcs.update((q, r) for q in points)
            arcs.add((r, x))
    times.update((x, len(moves) + 1) for x in taxa)
    return root, times, arcs


def search(taxa, profile, k, binary):
    """Return a minimum-rank network under budget or None, for a good profile."""
    plan = optimal_plan(taxa, profile, k, binary)
    return None if plan is None else build_network(taxa, plan)


@lru_cache(None)
def picking(taxa, profile, k, binary):
    """Try every label and donor subset directly, without a chart or a sweep."""
    if len(taxa) == 1:
        return ()
    for x in sorted(taxa):
        sets = [siblings(taxa, t, x) for t in profile]
        if not all(sets):
            continue
        cap = min(len(taxa) - 1, k + 1, 2 if binary else len(taxa))
        for d in range(1, cap + 1):
            for donors in combinations(sorted(taxa - {x}), d):
                if all(a.intersection(donors) for a in sets):
                    tail = picking(taxa - {x}, restrict(taxa, profile, x), k + 1 - d, binary)
                    if tail is not None:
                        return ((x, donors),) + tail
    return None


def joins(parts):
    """Generate all rooted binary resolutions of distinguishable child clades."""
    if len(parts) == 1:
        yield frozenset()
        return
    for m in range(len(parts) - 1):
        for others in combinations(range(1, len(parts)), m):
            chosen = {0, *others}
            a = [p for i, p in enumerate(parts) if i in chosen]
            b = [p for i, p in enumerate(parts) if i not in chosen]
            split = {frozenset().union(*g) for g in (a, b) if len(g) > 1}
            for left, right in product(joins(a), joins(b)):
                yield frozenset(split) | left | right


def children(taxa, row):
    family = set(row) | {taxa} | {frozenset((x,)) for x in taxa}
    return {c: tuple(d for d in family if d < c and not any(d < e < c for e in family))
            for c in family}


def refinements(taxa, row):
    top = children(taxa, row)
    lists = [list(joins(parts)) for parts in top.values() if len(parts) > 2]
    return frozenset(row.union(*s) for s in product(*lists))


def profile_statistics(taxa, row):
    top = children(taxa, row)

    def height(c):
        return int(len(top[c]) > 2) + max((height(d) for d in top[c]), default=0)

    bottoms = sum(bool(p) and all(len(d) == 1 for d in p) for p in top.values())
    return bottoms, height(taxa), max(map(len, top.values()))
