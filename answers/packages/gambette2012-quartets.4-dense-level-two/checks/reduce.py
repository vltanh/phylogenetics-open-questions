"""Dense positive quartet system from a graph's 3-coloring instance.

Taxa 0, 1, 2 are the left anchors. Taxa 3 through n+2 are the
vertices in order, and n+3, n+4, n+5 are the right anchors.
"""

from itertools import combinations


def pairing(a, b, c, d):
    return tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))


def all_pairings(a, b, c, d):
    return {pairing(a, b, c, d), pairing(a, c, b, d), pairing(a, d, b, c)}


def anchor_pairs(n):
    return tuple((i, n + 3 + i) for i in range(3))


def anchor_profile(n):
    anchors = anchor_pairs(n)
    side = {x: i for i, pair in enumerate(anchors) for x in pair}
    quartets = set()
    for four in combinations(sorted(side), 4):
        local = all_pairings(*four)
        if len({side[x] for x in four}) == 2:
            first, second = sorted({side[x] for x in four})
            a, b = anchors[first]
            c, d = anchors[second]
            local.remove(pairing(a, d, b, c))
        quartets.update(local)
    return quartets


def dense_instance(n, edges):
    anchors = anchor_pairs(n)
    out = anchor_profile(n)
    for x in range(3, n + 3):
        for i, pair in enumerate(anchors):
            b, c = (j for j in range(3) if j != i)
            for q in pair:
                out.add(pairing(x, b, q, c))
    for u, v in edges:
        x, y = u + 3, v + 3
        for a, b in anchors:
            out.add(pairing(a, x, b, y))
            out.add(pairing(a, y, b, x))
    for a, b, c, d in combinations(range(n + 6), 4):
        out.add(pairing(a, b, c, d))
    return out


def colored_arms(colors):
    return tuple(
        (a,) + tuple(x + 3 for x, color in enumerate(colors) if color == arm) + (b,)
        for arm, (a, b) in enumerate(anchor_pairs(len(colors)))
    )


# In six-anchor order, the supplementary resolution for each of the 15 four-sets.
SECOND = (
    (0, 2, 1, 3), (0, 2, 1, 4), (0, 5, 1, 2), (0, 3, 1, 4), (0, 3, 1, 5),
    (0, 4, 1, 5), (0, 3, 2, 4), (0, 3, 2, 5), (0, 4, 2, 5), (0, 4, 3, 5),
    (1, 3, 2, 4), (1, 5, 2, 3), (1, 4, 2, 5), (1, 5, 3, 4), (2, 5, 3, 4),
)


def two_per_cell_instance(n, edges):
    anchors = anchor_pairs(n)
    anchor_order = (0, 1, 2, n + 3, n + 4, n + 5)
    out = {pairing(*(anchor_order[i] for i in quartet)) for quartet in SECOND}
    for x in range(3, n + 3):
        for end in (0, 1):
            a, b, c = (p[end] for p in anchors)
            out.add(pairing(x, b, a, c))
    for u, v in edges:
        x, y = u + 3, v + 3
        for a, b in anchors:
            out.add(pairing(a, x, b, y))
            out.add(pairing(a, y, b, x))
    out.update(pairing(*four) for four in combinations(range(n + 6), 4))
    return out
