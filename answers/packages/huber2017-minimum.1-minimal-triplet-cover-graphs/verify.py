"""Verify by explicit edge-subdivision trees and individual edge deletion."""

from itertools import combinations, permutations, product
from math import prod
from recognize import count_realizations


def tree_edges(n):
    # Internal vertices have negative labels. Delete the newest leaf and
    # suppress its parent to recover the unique predecessor at each step.
    trees = [((0, -1), (1, -1), (2, -1))]
    for leaf in range(3, n):
        v = 1 - leaf
        trees = [
            old[:i] + old[i+1:] + ((a, v), (b, v), (leaf, v))
            for old in trees for i, (a, b) in enumerate(old)
        ]
    return trees


def make_rows(tree, pair_bits):
    adjacency = {}
    for a, b in tree:
        adjacency.setdefault(a, []).append(b)
        adjacency.setdefault(b, []).append(a)
    rows = []
    for v, neighbors in adjacency.items():
        if v >= 0:
            continue
        parts = []
        for neighbor in neighbors:
            part = []
            stack = [(neighbor, v)]
            while stack:
                current, prev = stack.pop()
                if current >= 0:
                    part.append(current)
                stack.extend((w, current) for w in adjacency[current] if w != prev)
            parts.append(part)
        rows.append([
            sum(pair_bits[tuple(sorted(edge))] for edge in combinations(triple, 2))
            for triple in product(*parts)
        ])
    return rows


def is_minimal(mask, rows):
    def covers(m):
        return all(any(w & m == w for w in row) for row in rows)

    if not covers(mask):
        return False
    remaining = mask
    while remaining:
        bit = remaining & -remaining
        if covers(mask ^ bit):
            return False
        remaining ^= bit
    return True


def orbit_representatives(n, pairs, pair_bits):
    """One graph per relabelling orbit, with orbit size computed directly."""
    seen = set()
    maps = [[pair_bits[tuple(sorted((perm[a], perm[b])))] for a, b in pairs]
            for perm in permutations(range(n))]
    for mask in range(1 << len(pairs)):
        if mask in seen:
            continue
        indices = [i for i in range(len(pairs)) if mask & (1 << i)]
        orbit = {sum(image[i] for i in indices) for image in maps}
        seen.update(orbit)
        yield mask, len(orbit)


def exhaustive(n, selected=None):
    taxa = [str(i) for i in range(n)]
    pairs = list(combinations(range(n), 2))
    pair_bits = {edge: 1 << i for i, edge in enumerate(pairs)}
    trees = tree_edges(n)
    assert len(trees) == prod(range(1, 2*n - 4, 2))
    all_rows = [make_rows(t, pair_bits) for t in trees]
    if selected is None:
        graphs = (orbit_representatives(n, pairs, pair_bits) if n == 6 else
                  ((mask, 1) for mask in range(1 << len(pairs))))
    else:
        graphs = [(sum(pair_bits[edge] for edge in selected), 1)]
    accepted = 0
    checked = 0
    nonminimum_orbits = []
    for mask, multiplicity in graphs:
        checked += multiplicity
        edges = [(taxa[a], taxa[b]) for (a, b), bit in pair_bits.items() if mask & bit]
        by_deletion = sum(is_minimal(mask, rows) for rows in all_rows)
        by_recursion = count_realizations(taxa, edges)
        assert by_deletion == by_recursion, (edges, by_deletion, by_recursion)
        accepted += multiplicity * (by_deletion > 0)
        if n == 6 and selected is None and by_deletion and mask.bit_count() > 2*n - 3:
            # Isomorphism type: two nonadjacent degree-four vertices, each
            # adjacent to the remaining four, which induce a perfect matching.
            edge_set = {edge for edge, bit in pair_bits.items() if mask & bit}
            hubs = [v for v in range(n) if sum(v in e for e in edge_set) == 4]
            others = set(range(n)) - set(hubs)
            assert len(hubs) == 2 and tuple(hubs) not in edge_set
            assert all(tuple(sorted((u,v))) in edge_set for u in hubs for v in others)
            assert all(sum(v in e and set(e) <= others for e in edge_set) == 1 for v in others)
            nonminimum_orbits.append((multiplicity, by_deletion))
    if selected is None:
        assert checked == (1 << len(pairs))
        if n == 6:
            assert nonminimum_orbits == [(45, 24)]
        print(f"n={n}: {accepted} of {checked} graphs occur")
    else:
        print(f"n={n}: {by_recursion} of {len(trees)} trees realize the example")
    return by_recursion if selected is not None else accepted


if __name__ == "__main__":
    for size in (3, 4, 5, 6):
        exhaustive(size)
    # Example 2 from Huber, Moulton and Steel (2017).
    labels = "abcdefgh"
    selected = [tuple(sorted(labels.index(x) for x in cord))
                for cord in "ab ac bc cd bd ce de df ef ah ag fg fh gh".split()]
    assert exhaustive(8, selected) == 324
    # A nonsparse graph: K4 on abcd and ears on ad, bc, ac, bd.
    labels = "abcdpqwz"
    selected = [tuple(sorted(labels.index(x) for x in cord))
                for cord in "ab ac ad ap aw bc bd bq bz cd cq cw dp dz".split()]
    assert exhaustive(8, selected) == 210
