"""Finite checks for the character compression manuscript."""

from itertools import combinations
from random import Random


def edge(a, b):
    return (a, b) if a < b else (b, a)


def trees(n):
    """Generate every labelled binary tree by inserting the last leaf on an edge."""
    current = [frozenset((i, n) for i in range(3))]
    for leaf in range(3, n):
        internal = n + leaf - 2
        next_trees = []
        for tree in current:
            for a, b in sorted(tree):
                other = tree - {(a, b)}
                next_trees.append(other | {edge(a, internal), edge(b, internal), (leaf, internal)})
        current = next_trees
    return current


def reachable(tree, start):
    component = {start}
    while True:
        old = len(component)
        for a, b in tree:
            if a in component or b in component:
                component.update((a, b))
        if len(component) == old:
            return component


def path(tree, start, end):
    stack = [(start, (start,))]
    while stack:
        v, prefix = stack.pop()
        if v == end:
            return prefix
        for a, b in tree:
            if a == v and b not in prefix:
                stack.append((b, (*prefix, b)))
            elif b == v and a not in prefix:
                stack.append((a, (*prefix, a)))
    raise ValueError("disconnected tree")


def partitions(n):
    def extend(profile):
        if len(profile) == n:
            yield profile
        else:
            for state in range(max(profile) + 2):
                yield from extend((*profile, state))

    yield from extend((0,))


def blocks(profile):
    return [tuple(i for i, state in enumerate(profile) if state == s) for s in sorted(set(profile))]


def character_quartets(profile):
    return [
        tuple(sorted(((a[0], x), (b[0], y))))
        for a, b in combinations(blocks(profile), 2)
        for x in a[1:]
        for y in b[1:]
    ]


def displays(paths, quartet):
    ab, cd = quartet
    return paths[ab].isdisjoint(paths[cd])


def convex(paths, profile):
    hulls = []
    for block in blocks(profile):
        hull = set(block)
        for pair in combinations(block, 2):
            hull.update(paths[pair])
        hulls.append(hull)
    return all(a.isdisjoint(b) for a, b in combinations(hulls, 2))


def pair_coordinates(n, root):
    return {
        pair: index
        for index, pair in enumerate(combinations((i for i in range(n) if i != root), 2))
    }


def quartet_row(coordinates, quartet):
    ab, cd = quartet
    result = 0
    for a in ab:
        for b in cd:
            pair = edge(a, b)
            if pair in coordinates:
                result ^= 1 << coordinates[pair]
    return result


def edge_vector(coordinates, side):
    return sum(1 << i for (a, b), i in coordinates.items() if a in side and b in side)


def annihilates(row, vector):
    return (row & vector).bit_count() % 2 == 0


def rank(vectors):
    pivot_at = {}
    for vector in vectors:
        while vector:
            index = vector.bit_length() - 1
            if index not in pivot_at:
                pivot_at[index] = vector
                break
            vector ^= pivot_at[index]
    return len(pivot_at)


def select_characters(n, family, root=0):
    dimension_bound = (n - 2) * (n - 3) // 2
    coords = pair_coordinates(n, root)
    kernel = [1 << i for i in range(len(coords))]
    origins = {}
    for index, profile in enumerate(family):
        for quartet in character_quartets(profile):
            origins.setdefault(quartet, index)
    selected = set()
    pivots = 0
    for quartet, index in origins.items():
        row = quartet_row(coords, quartet)
        for pivot, vector in enumerate(kernel):
            if not annihilates(row, vector):
                kernel.pop(pivot)
                kernel = [
                    other if annihilates(row, other) else other ^ vector
                    for other in kernel
                ]
                selected.add(index)
                pivots += 1
                break
        if pivots > dimension_bound:
            break
    return selected


def check(n):
    leaf_pairs = list(combinations(range(n), 2))
    quartets = sorted({
        tuple(sorted((ab, cd)))
        for ab, cd in combinations(leaf_pairs, 2)
        if set(ab).isdisjoint(cd)
    })
    all_profiles = list(partitions(n))
    convex_masks = {profile: 0 for profile in all_profiles}
    all_trees = trees(n)
    for tree_index, tree in enumerate(all_trees):
        paths = {pair: set(path(tree, *pair)) for pair in leaf_pairs}
        shown = {q for q in quartets if displays(paths, q)}
        for profile in all_profiles:
            agrees = convex(paths, profile)
            assert agrees == all(q in shown for q in character_quartets(profile))
            if agrees:
                convex_masks[profile] |= 1 << tree_index
        for root in range(n):
            coordinates = pair_coordinates(n, root)
            vectors = [
                edge_vector(coordinates, set(range(n)) - reachable(tree - {e}, root))
                for e in tree
            ]
            assert rank(vectors) == n - 2
            for q in quartets:
                row = quartet_row(coordinates, q)
                assert (q in shown) == all(annihilates(row, z) for z in vectors)

    full_mask = (1 << len(all_trees)) - 1

    def common_mask(family):
        mask = full_mask
        for profile in family:
            mask &= convex_masks[profile]
        return mask

    def check_family(family):
        selected = select_characters(n, family)
        original = common_mask(family)
        assert original == common_mask(family[i] for i in selected)
        maximum = (n - 2) * (n - 3) // 2 + int(not original)
        assert len(selected) <= maximum

    for family in combinations(all_profiles, 2):
        check_family(family)
    rng = Random(n)
    for _ in range(300):
        check_family(rng.choices(all_profiles, k=rng.randrange(24)))
    for tree_index in range(len(all_trees)):
        compatible = [c for c in all_profiles if convex_masks[c] & (1 << tree_index)]
        check_family(compatible)
    print(f"n={n}: {len(all_trees)} labelled trees, {len(all_profiles)} partitions")


if __name__ == "__main__":
    for n in range(4, 7):
        check(n)
