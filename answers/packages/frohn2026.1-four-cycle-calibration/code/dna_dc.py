"""Calibrated DNA dyadic closure using balanced group characters.

Rows are indexed in the order supplied. Profiles encode the displayed split of a
bridge or the missing split of a cycle. The network is represented by edge
clusters oriented away from taxon 0 and the cyclic port orders at branching
clusters, with the hybrid port specified on cycles of length at least five.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb, fsum, log, sqrt

DNA = "ACGT"
CHAR = (1, 2, 3)
GROUP = range(4)
SIGN = tuple(tuple((-1) ** ((s & x).bit_count()) for x in GROUP) for s in GROUP)
BALANCED = tuple((a, b, c, a ^ b ^ c) for a, b, c in product(GROUP, repeat=3))


def signed_pattern(s, x):
    return SIGN[s[0]][x[0]] * SIGN[s[1]][x[1]] * SIGN[s[2]][x[2]] * SIGN[s[3]][x[3]]


def moments(counts):
    """Empirical character expectations from a histogram of encoded columns."""
    k = sum(counts.values())
    if k <= 0:
        raise ValueError("empty histogram")
    return {s: sum(c * signed_pattern(s, x) for x, c in counts.items()) / k for s in BALANCED}


def pairing(a, b, c, d):
    return tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))


def bridge(a, b, c, d):
    return "bridge", pairing(a, b, c, d)


def cycle(a, b, c, d):
    return "cycle", pairing(a, c, b, d)


def key(profile):
    return tuple(sorted(sum(profile[1], ())))


def mixed_values(F, q, s):
    """All crossing contrasts for the proposed split s."""
    for order in permutations(q):
        if cycle(*order)[1] != s:
            continue
        p = tuple(order.index(u) for u in q)

        def read(x):
            return F[tuple(x[i] for i in p)]

        M = {(i, j): fsum(read((i, j, i ^ r, j ^ r)) for r in GROUP)
             for i, j in product(GROUP, repeat=2)}
        for flip in (False, True):
            def w(i, j):
                return M[i, i ^ j if flip else j]

            for a, b, c in permutations(CHAR):
                yield fsum((w(a, b), w(b, a), w(c, c), w(0, 0),
                            -w(a, a), -w(b, b), -w(c, 0), -w(0, c)))


def classify(Q, q, eta):
    """Return the unique accepted profile, or None for an inconclusive test."""
    v = min(Q.values())
    if v <= 2 * eta:
        return None
    d = eta / (v - eta)
    F = {e: log(x) for e, x in Q.items()}
    scores = {}
    for u in q[1:]:
        s = pairing(q[0], u, *(x for x in q if x not in (q[0], u)))
        scores[s] = F[1, 1, 1, 1] - fsum(F[tuple(int(x in side) for x in q)] for side in s)
    if min(scores.values()) > 3 * d:
        best = [s for s in scores if scores[s] == max(scores.values())]
        return ("cycle", best[0]) if len(best) == 1 else None
    candidates = [s for s in scores if abs(scores[s]) <= 3 * d
                  and all(abs(z) <= 32 * d for z in mixed_values(F, q, s))]
    return ("bridge", candidates[0]) if len(candidates) == 1 else None


def dyadic(n, initial):
    """Saturate R1 through R4. Return None for a contradiction."""
    known = set(initial)
    by_key = {key(p): p for p in known}
    if len(known) != len(by_key):
        return None
    changed = True
    while changed:
        changed = False
        for a, b, c, d, e in permutations(range(n), 5):
            extra = []
            if bridge(a, b, c, d) in known:
                if bridge(a, c, d, e) in known:
                    extra.extend((bridge(a, b, d, e), bridge(b, c, d, e)))
                if bridge(a, b, c, e) in known:
                    extra.append(bridge(a, b, d, e))
            if cycle(a, b, c, d) in known:
                if bridge(a, c, d, e) in known:
                    extra.extend((bridge(a, b, d, e), bridge(b, c, d, e)))
                if bridge(b, c, d, e) in known:
                    extra.append(cycle(a, b, c, e))
            for p in extra:
                if p in known:
                    continue
                if key(p) in by_key:
                    return None
                changed = True
                known.add(p)
                by_key[key(p)] = p
    return by_key


def reconstruct(n, profiles):
    """Recover the reduced network from a complete level-1 profile table."""
    X = frozenset(range(n))
    clusters = {X - {0}} | {frozenset([x]) for x in X - {0}}

    def trivial(a, b, c, d):
        p = bridge(a, b, c, d)
        return profiles[key(p)] == p

    for a, b in combinations(range(1, n), 2):
        A = frozenset(x for x in X - {0} if x in (a, b) or not trivial(a, b, x, 0))
        if all(trivial(i, j, u, v)
               for i, j in combinations(A, 2) for u, v in combinations(X - A, 2)):
            clusters.add(A)
    if any(U & V and not (U <= V or V <= U) for U, V in combinations(clusters, 2)):
        raise ValueError("incompatible edge splits")
    loops = {}
    for A in clusters:
        if len(A) == 1:
            continue
        children = [B for B in clusters if B < A and not any(B < C < A for C in clusters)]
        if len(children) == 2:
            continue
        sectors = {min(B): B for B in children + [X - A]}
        labels = sorted(sectors)
        opposites = set()
        hybrid = set(labels)
        for q in combinations(labels, 4):
            kind, split = profiles[q]
            if kind == "cycle":
                opposites.update(split)
                hybrid.intersection_update(q)
        adjacent = {v: sorted(x for x in labels if x != v and tuple(sorted((v, x))) not in opposites)
                    for v in labels}
        if any(len(t) != 2 for t in adjacent.values()) or (len(labels) > 4 and len(hybrid) != 1):
            raise ValueError("incompatible circular orders")
        order = [0]
        while len(order) < len(labels):
            step = [x for x in adjacent[order[-1]] if x not in order]
            if not step:
                raise ValueError("broken cycle")
            order.append(step[0])
        if 0 not in adjacent[order[-1]]:
            raise ValueError("open cycle")
        loops[A] = (tuple(sectors[i] for i in order),
                    sectors[next(iter(hybrid))] if len(labels) > 4 else None)
    return clusters, loops


def scan(n, tables, eta):
    """Process exact width ties together. Return the first complete network and table."""
    if set(tables) != set(combinations(range(n), 4)) or n < 4 or eta <= 0:
        raise ValueError("expected every quartet and a positive tolerance")
    widths = {q: min(Q.values()) for q, Q in tables.items()}
    known = {}
    for v in sorted(set(widths.values()), reverse=True):
        for q in tables:
            if widths[q] == v:
                p = classify(tables[q], q, eta)
                if p is None or (q in known and known[q] != p):
                    return None
                known[q] = p
        known = dyadic(n, known.values())
        if known is None:
            return None
        if len(known) == len(tables):
            try:
                return reconstruct(n, known), known
            except ValueError:
                return None
    return None


def infer(rows, delta):
    """Input DNA strings in leaf order, with no gaps or ambiguous symbols."""
    n = len(rows)
    if n < 4 or len({len(r) for r in rows}) != 1 or not rows[0] or not 0 < delta < 1:
        raise ValueError("expected a nonempty rectangular alignment, n >= 4 and 0 < delta < 1")
    encoded = [tuple(map(DNA.index, row)) for row in rows]
    tables = {q: moments(Counter(zip(*(encoded[i] for i in q))))
              for q in combinations(range(n), 4)}
    return scan(n, tables, sqrt(2 * log(128 * comb(n, 4) / delta) / len(rows[0])))
