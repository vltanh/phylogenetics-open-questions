"""Independently enumerate binary X-trees and their minimal definitive sets for n <= 6."""
from itertools import combinations
from math import comb, prod


def trees(n):
    """Insert leaf n-1 into every edge. Deleting that leaf is the unique inverse."""
    if n == 3:
        yield [(0, -1), (1, -1), (2, -1)]
        return
    new_node = 2 - n
    for smaller in trees(n - 1):
        for i, (u, v) in enumerate(smaller):
            yield smaller[:i] + smaller[i+1:] + [(u, new_node), (v, new_node), (n-1, new_node)]


def leaf_distances(edges, n):
    adjacent = {}
    for a, b in edges:
        adjacent.setdefault(a, []).append(b)
        adjacent.setdefault(b, []).append(a)
    distances = {}
    for x in range(n):
        stack = [(x, None, 0)]
        while stack:
            y, parent, distance = stack.pop()
            if y > x:
                distances[x, y] = distance
            stack.extend((z, y, distance+1) for z in adjacent[y] if z != parent)
    return distances


def quartet_types(distances, n):
    profile = []
    for a, b, c, d in combinations(range(n), 4):
        sums = [distances[a, b] + distances[c, d],
                distances[a, c] + distances[b, d],
                distances[a, d] + distances[b, c]]
        assert sorted(sums)[0] < sorted(sums)[1] == sorted(sums)[2]
        profile.append(sums.index(min(sums)))
    return tuple(profile)


def extremum(n):
    profiles = [quartet_types(leaf_distances(tree, n), n) for tree in trees(n)]
    assert len(profiles) == len(set(profiles)) == prod(range(1, 2*n-4, 2))
    # Each entry records the trees that display one resolution of one four-set.
    full_set = (1 << len(profiles)) - 1
    supports = [[0]*3 for _ in range(comb(n, 4))]
    for tree, profile in enumerate(profiles):
        for i, resolution in enumerate(profile):
            supports[i][resolution] |= 1 << tree

    maximum = 0
    for tree, profile in enumerate(profiles):
        survivor = [full_set] * (1 << len(profile))
        for subset in range(1, len(survivor)):
            bit = subset & -subset
            i = bit.bit_length() - 1
            survivor[subset] = survivor[subset ^ bit] & supports[i][profile[i]]
            if survivor[subset] != 1 << tree:
                continue
            remaining = subset
            while remaining:
                removed = remaining & -remaining
                if survivor[subset ^ removed] == 1 << tree:
                    break
                remaining ^= removed
            else:
                maximum = max(maximum, subset.bit_count())
    return len(profiles), maximum


if __name__ == "__main__":
    for n, expected in [(4, 1), (5, 2), (6, 4)]:
        count, maximum = extremum(n)
        print(f"{n} leaves, {count} trees, maximum {maximum}, upper bound {comb(n-2, 2)}")
        assert maximum == expected and maximum <= comb(n-2, 2)
