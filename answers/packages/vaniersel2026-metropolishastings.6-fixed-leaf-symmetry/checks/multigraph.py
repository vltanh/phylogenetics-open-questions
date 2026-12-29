"""Exhaust tiny tiers with parallel arcs and test the counting maps on representatives."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from census import ROOT, TREE, RETICULATION, adjacency, canonical, layer_networks


def checked(kinds, arcs):
    """Validate degrees and acyclicity before reducing to a class."""
    n = sum(k[0] == 3 for k in kinds)
    r = kinds.count(RETICULATION)
    assert kinds.count(ROOT) == 1 and kinds.count(TREE) == n + r - 1
    assert sorted(k[1] for k in kinds if k[0] == 3) == list(range(n))
    parents, children = adjacency(kinds, arcs)
    for v, kind in enumerate(kinds):
        deg = {ROOT: (0, 1), TREE: (1, 2), RETICULATION: (2, 1)}.get(kind, (1, 0))
        assert (len(parents[v]), len(children[v])) == deg
    pending = set(range(len(kinds)))
    while ready := {x for x in pending if pending.isdisjoint(parents[x])}:
        pending.difference_update(ready)
    assert not pending
    return canonical(kinds, arcs)


def pack(vertices, arcs):
    numbers = {v: i for i, v in enumerate(vertices)}
    edges = tuple((numbers[u], numbers[v]) for u, v in arcs)
    return tuple(vertices.values()), edges


def automorphisms(kinds, arcs):
    parents, children = adjacency(kinds, arcs)
    blocks = defaultdict(list)
    for v, kind in enumerate(kinds):
        key = (kind, tuple(sorted(kinds[p] for p in parents[v])),
               tuple(sorted(kinds[w] for w in children[v])))
        blocks[key].append(v)
    vertices = [v for vs in blocks.values() for v in vs]
    weights = Counter(arcs)
    for perm in product(*(permutations(vs) for vs in blocks.values())):
        image = dict(zip(vertices, (x for block in perm for x in block), strict=True))
        if all(weights[image[x], image[y]] == m for (x, y), m in weights.items()):
            yield image


def roundtrip(kinds, arcs, key, image, lower):
    """Fold a minimum-support automorphism, encode its region, and decode it."""
    moved = {x for x, y in image.items() if x != y}
    assert moved and all(image[image[x]] == x for x in moved)
    center = {x: min(x, y) for x, y in image.items()}
    site = {center[x] for x in moved}
    for x, y in arcs:
        if (x in moved) != (y in moved):
            u, v = (y, x) if x in moved else (x, y)
            assert center[u] in (u, center[v])
            center[u] = center[v]
    base = {v: kinds[v] for v in sorted(set(center.values()))}
    edges = [(center[x], center[y]) for x, y in arcs
             if x not in moved and y not in moved or x < image[x] and y in moved]
    d = kinds.count(RETICULATION) - list(base.values()).count(RETICULATION)
    assert 2 <= d and len(site) <= 2 * d
    small, _ = checked(*pack(base, edges))
    assert small in lower[-d]

    stars = {u: {u} for u in base}
    for x, y in edges:
        stars[x].add(y)
        stars[y].add(x)
    assert all(len(star) <= 5 for star in stars.values())
    fibers = {u: [x for x, v in center.items() if v == u] for u in base}
    slot = {x: i for fiber in fibers.values() for i, x in enumerate(fiber)}
    weights = Counter(arcs)
    labels = {}
    for u, fiber in fibers.items():
        if u not in site:
            assert fiber == [u]
            continue
        assert len(fiber) <= 6 and all(kinds[x] in (TREE, RETICULATION) for x in fiber)
        star = sorted(stars[u])
        labels[u] = (
            [v in site for v in star],
            [kinds[x] for x in fiber],
            [(slot[x], j, slot[y], weights[x, y], weights[y, x])
             for x in fiber for j, v in enumerate(star) for y in fibers[v]],
        )

    # The decoder uses the folded graph, an initial vertex and the exposed labels.
    pending = {min(site)}
    seen = set()
    vertices = {}
    decoded = {}
    while pending:
        u = min(pending)
        pending.remove(u)
        seen.add(u)
        mask, types, links = labels[u]
        star = sorted(stars[u])
        pending.update(v for v, marked in zip(star, mask, strict=True) if marked and v not in seen)
        for i, kind in enumerate(types):
            vertices[u, i] = kind
        for i, j, t, a, b in links:
            x, y = (u, i), (star[j], t)
            assert decoded.setdefault((x, y), a) == a
            assert decoded.setdefault((y, x), b) == b
    assert seen == site
    for u, kind in base.items():
        if u not in seen:
            vertices[u, 0] = kind
    for (u, v), mult in Counter(edges).items():
        if u not in seen and v not in seen:
            decoded[(u, 0), (v, 0)] = mult
    restored, _ = checked(*pack(vertices, Counter(decoded).elements()))
    assert restored == key
    return d


def suppression(kinds, arcs, t, u, double, smaller):
    """Erase the endpoints of a marked arc and reinsert them on the ordered bypasses."""
    rest = list(arcs)
    rest.remove((t, u))
    parents, children = adjacency(kinds, rest)
    a, = parents[t]
    b, = children[t]
    c, = parents[u]
    d, = children[u]
    if double:
        assert b == u and c == t
        bypass = [(a, d)]
    else:
        bypass = [(a, b), (c, d)]
    vertices = {x: k for x, k in enumerate(kinds) if x not in {t, u}}
    edges = [(x, y) for x, y in rest if x in vertices and y in vertices] + bypass
    small, _ = checked(*pack(vertices, edges))
    assert small in smaller
    for edge in bypass:
        edges.remove(edge)
    vertices[t] = TREE
    vertices[u] = RETICULATION
    edges.extend([(a, t), (t, u), (u, d)])
    edges.extend([(t, u)] if double else [(t, b), (c, u)])
    assert checked(*pack(vertices, edges)) == checked(kinds, arcs)
    return small, bypass


def crossed(kinds, arcs, v):
    a, b = [y for x, y in arcs if x == v]
    u, w, i, j = range(len(kinds), len(kinds) + 4)
    edges = [(x, y) for x, y in arcs if x != v]
    edges.extend([(v, u), (v, w), (u, i), (u, j), (w, i), (w, j), (i, a), (j, b)])
    result, order = checked(kinds + (TREE, TREE, RETICULATION, RETICULATION), edges)
    assert order == 2
    return result


def insertion(kinds, arcs, pair):
    (a, b), (c, d) = sorted(pair)
    t, u = len(kinds), len(kinds) + 1
    edges = [e for e in arcs if e not in pair]
    edges.extend([(a, t), (t, b), (c, u), (u, d), (t, u)])
    assert len(set(edges)) == len(edges)
    return checked(kinds + (TREE, RETICULATION), edges)


def check_tier(n, r, lower, summary):
    classes = {}
    for kinds, arcs in layer_networks(n, r, parallel=True):
        key, order = checked(kinds, arcs)
        if key in classes:
            assert classes[key][2] == order
        else:
            classes[key] = kinds, arcs, order
    total = len(classes)
    weight = Fraction()
    simple = rigid = moved = marked = doubles = 0
    losses = Counter()
    for key, (kinds, arcs, order) in classes.items():
        parallel = [e for e, m in Counter(arcs).items() if m == 2]
        if order > 1 or n + r <= 4:
            group = list(automorphisms(kinds, arcs))
            assert len(group) == order
            if order > 1:
                moved += 1
                by_size = defaultdict(list)
                for image in group:
                    d = sum(x != y for x, y in image.items())
                    if d:
                        by_size[d].append(image)
                for image in by_size[min(by_size)]:
                    losses[roundtrip(kinds, arcs, key, image, lower)] += 1

        for t, u in parallel:
            small, bypass = suppression(kinds, arcs, t, u, True, lower[-1])
            if len(parallel) == 1:
                _, edges, _ = lower[-1][small]
                assert sum(m == 2 for m in Counter(edges).values()) <= 1
            doubles += 1
        if parallel:
            continue
        simple += 1
        rigid += (order == 1)
        weight += Fraction(1, order)
        assert 2**r % order == 0
        chords = [(t, u) for t, u in arcs if kinds[t] == TREE and kinds[u] == RETICULATION]
        assert len(chords) >= r
        for t, u in chords:
            suppression(kinds, arcs, t, u, False, lower[-1])
            marked += 1

    count = 2 * n + 3 * r - 1
    t = n + r - 1
    assert simple * 2**t * factorial(t) * factorial(r) <= factorial(count)
    assert weight * 2**(t + r) * factorial(t) * factorial(r) <= factorial(count)
    if r:
        prev = summary[-1]
        m = count - 3
        assert 2 * total <= 2 * (simple + moved) + (m + 1) * prev["total"] + m * prev["simple"]
        assert r * rigid <= m**2 * prev["total"]
        assert m * (m - 1) * Fraction(prev["weight"]) <= 4 * r * weight
        for kinds, arcs, _ in lower[-1].values():
            if len(set(arcs)) == len(arcs):
                for pair in combinations(arcs, 2):
                    key, order = insertion(kinds, arcs, pair)
                    assert key in classes and classes[key][2] == order
    expanded = set()
    if r >= 2:
        for kinds, arcs, order in lower[-2].values():
            if order == 1 and len(set(arcs)) == len(arcs):
                for v, kind in enumerate(kinds):
                    if kind == TREE:
                        result = crossed(kinds, arcs, v)
                        assert result not in expanded and result in classes
                        expanded.add(result)
        assert len(expanded) == (t - 2) * summary[-2]["rigid"] <= simple - rigid
    else:
        assert moved == 0
    lower.append(classes)
    summary.append(dict(leaves=n, rank=r, total=total, moved=moved, simple=simple, rigid=rigid,
                        weight=str(weight), fold_losses=dict(sorted(losses.items())),
                        doubles=doubles, chords=marked, crossed=len(expanded)))


if __name__ == "__main__":
    results = []
    for n, maximum in ((1, 5), (2, 3), (3, 2), (4, 2)):
        lower = []
        for r in range(maximum + 1):
            check_tier(n, r, lower, results)
    print(json.dumps(results, indent=2))
