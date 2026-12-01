#!/usr/bin/env python3
"""Concrete duplication-plus-loss MinSGT gap reduction.

Trees are canonical nested pairs with distinct nonnegative integer leaf labels.
The original graph-triplet gadget is Lafond--Ouangraoua--El-Mabrouk (2015).
The new construction stretches the two species-root edges, covers the added
species by a forced dummy subtree, and extracts colorings from pure frontiers.
No external libraries are required.
"""
from functools import lru_cache
from itertools import combinations, product


def leaf(t):
    return isinstance(t, int)


@lru_cache(None)
def labels(t):
    return frozenset((t,)) if leaf(t) else labels(t[0]) | labels(t[1])


def node(a, b):
    return (a, b) if min(labels(a)) < min(labels(b)) else (b, a)


def balanced(xs):
    xs = tuple(xs)
    if len(xs) == 1:
        return xs[0]
    k = len(xs) // 2
    return node(balanced(xs[:k]), balanced(xs[k:]))


def restrict(t, keep):
    if leaf(t):
        return t if t in keep else None
    a, b = (restrict(x, keep) for x in t)
    return b if a is None else a if b is None else node(a, b)


@lru_cache(None)
def binary_trees(xs):
    xs = tuple(sorted(xs))
    if len(xs) == 1:
        return (xs[0],)
    ans = []
    a, tail = xs[0], xs[1:]
    for mask in range(1 << len(tail)):
        left = (a,) + tuple(x for i, x in enumerate(tail) if mask >> i & 1)
        right = tuple(x for i, x in enumerate(tail) if not (mask >> i & 1))
        if not right:
            continue
        ans.extend(node(u, v) for u in binary_trees(left) for v in binary_trees(right))
    return tuple(ans)


def paths(t, prefix=()):
    if leaf(t):
        return {t: prefix}
    return paths(t[0], prefix + (0,)) | paths(t[1], prefix + (1,))


def common_prefix(a, b):
    i = 0
    while i < min(len(a), len(b)) and a[i] == b[i]:
        i += 1
    return a[:i]


def reconciliation(t, species):
    """Literal LCA reconciliation: (duplications, losses, root location)."""
    addr = paths(species)

    def walk(x):
        if leaf(x):
            return 0, 0, addr[x]
        dl, ll, ml = walk(x[0])
        dr, lr, mr = walk(x[1])
        m = common_prefix(ml, mr)
        duplication = m == ml or m == mr
        losses = len(ml) + len(mr) - 2 * len(m) - (0 if duplication else 2)
        assert losses >= 0
        return dl + dr + duplication, ll + lr + losses, m

    return walk(t)


def cost(t, species):
    d, l, _ = reconciliation(t, species)
    return d + l


def triples(t):
    addr = paths(t)
    ans = set()
    for a, b, c in combinations(sorted(addr), 3):
        pairs = [((a, b), c), ((a, c), b), ((b, c), a)]
        for (x, y), z in pairs:
            if len(common_prefix(addr[x], addr[y])) > len(common_prefix(common_prefix(addr[x], addr[y]), addr[z])):
                ans.add((min(x, y), max(x, y), z))
    return frozenset(ans)


def displays(t, qs):
    return set(qs) <= triples(t)


def graph_triples(m, edges):
    ans = set()
    for v, w in edges:
        ans.update(((2*v, 2*v+1, 2*w), (2*v, 2*v+1, 2*w+1),
                    (2*w, 2*w+1, 2*v), (2*w, 2*w+1, 2*v+1)))
    return frozenset(ans)


def side_frontiers(t):
    f = [[], []]

    def walk(x):
        bits = {v % 2 for v in labels(x)}
        if len(bits) == 1:
            f[next(iter(bits))].append(labels(x))
        else:
            walk(x[0]); walk(x[1])

    walk(t)
    return tuple(tuple(part) for part in f)


def frontier_coloring(t, side):
    blocks = side_frontiers(t)[side]
    return {gene // 2: i for i, block in enumerate(blocks) for gene in block}


def is_coloring(colors, edges):
    return all(colors[v] != colors[w] for v, w in edges)


def chromatic_number(m, edges):
    for k in range(1, m + 1):
        for x in product(range(k), repeat=m):
            if is_coloring(x, edges):
                return k
    raise AssertionError("finite graph has no coloring")


def base_species(m):
    return node(balanced(range(0, 2*m, 2)), balanced(range(1, 2*m, 2)))


def stretch_species(m, k):
    base = base_species(m)
    chains = []
    for side in range(2):
        child = next(t for t in base if min(labels(t)) % 2 == side)
        for j in reversed(range(k)):
            child = node(2*m + side*k + j, child)
        chains.append(child)
    return node(*chains)


def separation_triples(a, z):
    a, z = tuple(sorted(a)), tuple(sorted(z))
    a0, z0 = a[0], z[0]
    return frozenset((min(a0, x), max(a0, x), z0) for x in a[1:]) | \
        frozenset((min(z0, x), max(z0, x), a0) for x in z[1:])


def instance(m, edges, k=None):
    base = base_species(m)
    height = max(map(len, paths(base).values()))
    bound = (2*m - 1) * (2*height + 1)
    k = bound + 3 if k is None else k
    assert k >= 1
    species = stretch_species(m, k)
    a = frozenset(range(2*m))
    z = labels(species) - a
    dummy = restrict(species, z)
    qs = graph_triples(m, edges) | separation_triples(a, z) | triples(dummy)
    # The anchor triplets already cover every old and dummy label, including
    # genes for isolated graph vertices. No singleton inputs are needed.
    assert frozenset(x for q in qs for x in q) == a | z
    return {"species": species, "base": base, "dummy": dummy, "triples": qs,
            "m": m, "k": k, "bound": bound, "genes": 2*m + 2*k}


def color_witness(m, colors):
    base = base_species(m)
    parts = []
    for color in sorted(set(colors)):
        keep = {2*v + bit for v in range(m) if colors[v] == color for bit in (0, 1)}
        parts.append(restrict(base, keep))
    out = parts[0]
    for t in parts[1:]:
        out = node(out, t)
    return out


if __name__ == "__main__":
    h = ((0, 1), (1, 2), (0, 2))
    data = instance(3, h, k=2)
    t = color_witness(3, (0, 1, 2))
    full = node(t, data["dummy"])
    print({"genes": data["genes"], "input_triplets": len(data["triples"]),
           "cost": cost(full, data["species"]), "frontiers": list(map(len, side_frontiers(t))),
           "compatible": displays(full, data["triples"])})
