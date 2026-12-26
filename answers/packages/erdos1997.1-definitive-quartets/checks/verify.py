#!/usr/bin/env python3
"""Compare compatibility-oracle reconstruction with exhaustive trees."""

from itertools import combinations, product
from random import Random


def connect(tree, u, v):
    tree.setdefault(u, set()).add(v)
    tree.setdefault(v, set()).add(u)


def edges(tree):
    return sorted((u, v) for u in tree for v in tree[u] if u < v)


def attach(tree, center, leaf):
    u, v = center
    result = {vertex: set(neighbors) for vertex, neighbors in tree.items()}
    fresh = min(tree) - 1
    result[u].remove(v)
    result[v].remove(u)
    for vertex in (u, v, leaf):
        connect(result, fresh, vertex)
    return result


def component(tree, start, parent):
    stack = [(start, parent)]
    while stack:
        u, v = stack.pop()
        yield u
        stack.extend((w, u) for w in tree[u] if w != v)


def distances(tree, start):
    dist = {start: 0}
    stack = [start]
    while stack:
        u = stack.pop()
        for v in tree[u] - dist.keys():
            dist[v] = dist[u] + 1
            stack.append(v)
    return dist


def quartet(a, b, c, d):
    return tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))


def profile(tree, n):
    dist = [distances(tree, leaf) for leaf in range(n)]
    ans = set()
    for a, b, c, d in combinations(range(n), 4):
        pairs = (quartet(a, b, c, d), quartet(a, c, b, d), quartet(a, d, b, c))
        ans.add(min(pairs, key=lambda q: sum(dist[u][v] for u, v in q)))
    return frozenset(ans)


def all_trees(n):
    tree = {-1: {0, 1, 2}, 0: {-1}, 1: {-1}, 2: {-1}}
    family = [tree]
    for leaf in range(3, n):
        family = [attach(before, center, leaf) for before in family for center in edges(before)]
    return family


def restore(n, query):
    """Anchor leaf 0. Query returns all feasible rooted outgroups of the three labels."""
    if n < 4:
        raise ValueError("quartet reconstruction requires at least four labels")
    tree = {-1: {0, 1, 2}, 0: {-1}, 1: {-1}, 2: {-1}}
    for x in range(3, n):
        candidate = set(edges(tree))
        while len(candidate) > 1:
            domain = {}
            for u, v in candidate:
                connect(domain, u, v)
            total = len(domain)
            for v in sorted(domain):
                sizes = [sum(1 for _ in component(domain, u, v)) for u in domain[v]]
                if 2 * max(sizes) <= total:
                    break
            parent, *children = sorted(tree[v], key=lambda u: (0 not in set(component(tree, u, v)), u))
            child_a, child_b = children
            a = min(u for u in component(tree, child_a, v) if u >= 0)
            b = min(u for u in component(tree, child_b, v) if u >= 0)
            replies = query(x, a, b)
            if not replies:
                return 'incompatible', None
            if len(replies) > 1:
                return 'ambiguous', (x, a, b, replies)
            direction = {x: parent, b: child_a, a: child_b}[next(iter(replies))]
            vertices = set(component(tree, direction, v)) | {v}
            candidate = {(u, w) for u, w in candidate if u in vertices and w in vertices}
            assert candidate
        tree = attach(tree, next(iter(candidate)), x)
    return 'unique', tree


def examine(n, profiles, systems):
    checks = 0
    for observed in systems:
        feasible = [p for p in profiles if observed <= p]
        calls = 0

        def ask(x, a, b):
            nonlocal calls
            calls += 3
            candidates = {x: quartet(0, x, a, b), a: quartet(0, a, x, b), b: quartet(0, b, x, a)}
            return {z for z, q in candidates.items() if any(q in p for p in feasible)}

        result, value = restore(n, ask)
        assert calls <= 3 * (n - 3) * (2*n - 6).bit_length()
        if len(feasible) == 1:
            assert result == 'unique' and profile(value, n) == feasible[0]
        elif feasible:
            assert result == 'ambiguous' and len(value[3]) >= 2
        else:
            assert result == 'incompatible'
        checks += 1
    return checks


def powerset(items):
    for k in range(len(items) + 1):
        for part in combinations(items, k):
            yield frozenset(part)


def split_sides(tree):
    """Read the tree's leaf partitions by removing each edge."""
    leaves = frozenset(v for v in tree if v >= 0)
    return frozenset(frozenset((side, leaves - side))
                     for u, v in edges(tree)
                     for side in (leaves.intersection(component(tree, u, v)),))


def compatible_reply(splits, x, a, b):
    """Read the quartet using edge splits rather than pair distances."""
    support = {0, x, a, b}
    sides = {part & support for split in splits for part in split if len(part & support) == 2}
    assert len(sides) == 2
    side_with_anchor, = (side for side in sides if 0 in side)
    outgroup, = side_with_anchor - {0}
    return outgroup


def check_large_ordinal():
    rng = Random(1471)
    for n in (4, 9, 21, 47):
        tree = {-1: {0, 1, 2}, 0: {-1}, 1: {-1}, 2: {-1}}
        for leaf in range(3, n):
            tree = attach(tree, rng.choice(edges(tree)), leaf)
        splits = split_sides(tree)
        calls = 0

        def ask(x, a, b):
            nonlocal calls
            calls += 3
            assert len({0, x, a, b}) == 4
            return {compatible_reply(splits, x, a, b)}

        verdict, inferred = restore(n, ask)
        assert verdict == "unique" and split_sides(inferred) == splits
        assert calls <= 3 * (n - 3) * (2*n - 6).bit_length()


def check_gate_gadgets():
    def relation(a, b, c):
        return sum((a, b, c)) == 1

    for x, y in product((0, 1), repeat=2):
        extensions = [(z, u, v, w) for z, u, v, w in product((0, 1), repeat=4)
                      if relation(1-x, z, u) and relation(1-y, z, v) and relation(x, v, w)]
        assert len(extensions) == 1 and extensions[0][0] == (x & y)
    for out in (0, 1):
        extensions = [(a, b, c) for a, b, c in product((0, 1), repeat=3)
                      if relation(out, a, b) and relation(out, a, c) and relation(out, b, c)]
        assert extensions == ([(0, 0, 0)] if out else [])


def main():
    profiles = [profile(tree, 5) for tree in all_trees(5)]
    universe = sorted(set.union(set(), *profiles))
    small = examine(5, profiles, powerset(universe))
    rng = Random(1799)
    larger = 0
    for n in (6, 7):
        profiles = [profile(tree, n) for tree in all_trees(n)]
        universe = sorted(set.union(set(), *profiles))
        systems = []
        for _ in range(150):
            source = sorted(rng.choice(profiles))
            systems.append(frozenset(rng.sample(source, rng.randrange(len(source) + 1))))
            systems.append(frozenset(rng.sample(universe, rng.randrange(len(source) + 1))))
        larger += examine(n, profiles, systems)
    check_large_ordinal()
    check_gate_gadgets()
    print({'exhaustive_five_taxon_systems': small, 'sampled_larger_systems': larger})
    print('Independent split-oracle and signed one-in-three gadget checks passed.')


if __name__ == '__main__':
    main()
