"""Exact census of small binary network tiers and explicit factorial families."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
import json


ROOT = (0, 0)
TREE = (1, 0)
RETICULATION = (2, 0)


def adjacency(kinds, arcs):
    parents = [[] for _ in kinds]
    children = [[] for _ in kinds]
    for u, v in arcs:
        children[u].append(v)
        parents[v].append(u)
    return parents, children


def canonical(kinds, arcs):
    """Get the canonical encoding and the number of leaf-fixing automorphisms."""
    parents, children = adjacency(kinds, arcs)
    palette = {kind: i for i, kind in enumerate(sorted(set(kinds)))}
    colors = [palette[kind] for kind in kinds]
    while True:
        signatures = [(color, tuple(sorted(colors[p] for p in parents[v])),
                       tuple(sorted(colors[w] for w in children[v])))
                      for v, color in enumerate(colors)]
        palette = {signature: i for i, signature in enumerate(sorted(set(signatures)))}
        refined = [palette[signature] for signature in signatures]
        if refined == colors:
            break
        colors = refined
    blocks = [[] for _ in range(len(palette))]
    for v, color in enumerate(colors):
        blocks[color].append(v)
    best = None
    multiplicity = 0
    for ordering in product(*(permutations(block) for block in blocks)):
        flattened = tuple(v for block in ordering for v in block)
        index = {v: i for i, v in enumerate(flattened)}
        code = tuple(sorted((index[u], index[v]) for u, v in arcs))
        if best is None or code < best:
            best = code
            multiplicity = 1
        elif code == best:
            multiplicity += 1
    return (tuple(kinds[v] for block in blocks for v in block), best), multiplicity


def layer_networks(n, r, *, parallel=False):
    """Generate rooted DAGs by longest-path level and sorted parent signatures."""
    kinds = [ROOT]
    available = [1]
    levels = [0]
    arcs = []
    leaves = set(range(n))
    trees = n + r - 1

    def search(t, h, previous):
        if t == h == 0 and not leaves:
            if not any(available):
                yield tuple(kinds), tuple(arcs)
            return
        open_parents = [i for i, remaining in enumerate(available) if remaining]
        options = []
        for p in open_parents:
            if t:
                options.append((TREE, (p,), 2))
            options.extend(((3, label), (p,), 0) for label in leaves)
        if h:
            options.extend((RETICULATION, pair, 1) for pair in combinations(open_parents, 2))
            if parallel:
                options.extend((RETICULATION, (p, p), 1) for p in open_parents if available[p] >= 2)
        for kind, parents, slots in options:
            depth = 1 + max(levels[p] for p in parents)
            key = depth, kind, parents
            if key < previous:
                continue
            v = len(kinds)
            kinds.append(kind)
            levels.append(depth)
            available.append(slots)
            for p in parents:
                arcs.append((p, v))
                available[p] -= 1
            if kind[0] == 3:
                leaves.remove(kind[1])
            yield from search(t - (kind == TREE), h - (kind == RETICULATION), key)
            if kind[0] == 3:
                leaves.add(kind[1])
            for p in parents:
                arcs.pop()
                available[p] += 1
            available.pop()
            levels.pop()
            kinds.pop()

    yield from search(trees, r, (0, ROOT, ()))


def contractible_gadgets(kinds, arcs):
    parents, children = adjacency(kinds, arcs)
    for s, kind in enumerate(kinds):
        if kind != TREE or not all(kinds[v] == TREE for v in children[s]):
            continue
        u, v = children[s]
        if set(children[u]) != set(children[v]) or not all(
                kinds[w] == RETICULATION for w in children[u]):
            continue
        x, y = children[u]
        (z,) = children[x]
        if children[y] != [z] or kinds[z] != RETICULATION:
            continue
        (p,) = parents[s]
        (c,) = children[z]
        if c not in children[p]:
            yield s


def census(n, r):
    shapes = {}
    histories = 0
    for kinds, arcs in layer_networks(n, r):
        key, order = canonical(kinds, arcs)
        if key not in shapes:
            weight = sum(1 for _ in contractible_gadgets(kinds, arcs))
            shapes[key] = order, weight
        else:
            assert shapes[key][0] == order
        histories += 1
    result = Counter(order for order, _ in shapes.values())
    weight = sum(Fraction(count, order) for order, count in result.items())
    marked_weight = sum(Fraction(marks, order) for order, marks in shapes.values())
    return {"leaves": n, "reticulations": r, "layer_histories": histories,
            "total": len(shapes), "by_automorphism_order": dict(sorted(result.items())),
            "reciprocal_weight": str(weight), "contractible_gadget_weight": str(marked_weight)}


def permutation_network(n, r, permutation):
    """Build a two-chain asymmetric network for the given permutation."""
    expected = r if n >= 2 else r - 2
    if n < 1 or r < 0 or expected < 0 or sorted(permutation) != list(range(expected)):
        raise ValueError("Invalid leaf count, reticulation count or permutation")
    kinds = [ROOT]
    arcs = []

    def node(kind):
        kinds.append(kind)
        return len(kinds) - 1

    def path(vertices):
        arcs.extend(zip(vertices, vertices[1:]))

    stem = node(TREE)
    path([0, stem])
    trees = [node(TREE) for _ in range(r if n >= 2 else r - 1)]
    retics = [node(RETICULATION) for _ in range(r)]
    a = node((3, 0))
    if n >= 2:
        b = node((3, 1))
        path([stem, *trees, a])
        path([stem, *retics, b])
        arcs.extend((trees[i], retics[j]) for i, j in enumerate(permutation))
        for label in range(2, n):
            p = next(v for v, w in arcs if w == b)
            arcs.remove((p, b))
            fork = node(TREE)
            arcs.extend(((p, fork), (fork, b), (fork, node((3, label)))))
    else:
        path([stem, *trees])
        path([stem, *retics, a])
        arcs.extend((trees[i], retics[j]) for i, j in enumerate(permutation))
        arcs.extend((trees[-1], v) for v in retics[-2:])
    return tuple(kinds), tuple(arcs)


def attach_gadget(kinds, arcs, arc=None):
    """Insert a three-reticulation gadget on the specified arc or above leaf zero."""
    kinds = list(kinds)
    arcs = list(arcs)
    if arc is None:
        a = kinds.index((3, 0))
        (p,) = (u for u, v in arcs if v == a)
    else:
        p, a = arc
    arcs.remove((p, a))
    start = len(kinds)
    s, u, v, x, y, z = range(start, start + 6)
    kinds.extend([TREE] * 3 + [RETICULATION] * 3)
    arcs.extend(((p, s), (s, u), (s, v), (u, x), (u, y), (v, x), (v, y),
                 (x, z), (y, z), (z, a)))
    return tuple(kinds), tuple(arcs)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("leaves", type=int)
    parser.add_argument("reticulations", type=int)
    args = parser.parse_args()
    if args.leaves < 1 or args.reticulations < 0:
        parser.error("Require a positive leaf count and a nonnegative reticulation count")
    print(json.dumps(census(args.leaves, args.reticulations), indent=2))


if __name__ == "__main__":
    main()
