"""Compare the ordering formula with a shortest-path search over physical histories."""

from collections import deque
from itertools import combinations, permutations


def family_leaves(family):
    return (2 * family, 2 * family + 1)


def leaf_pairs():
    return {pair: 1 << i for i, pair in enumerate(combinations(range(6), 2))}


def live_clades(split):
    clades = []
    for family in range(3):
        leaves = family_leaves(family)
        if split & (1 << family):
            clades.extend((leaf,) for leaf in leaves)
        else:
            clades.append(leaves)
    return clades


def flip_mask(left, right, pair_bits):
    return sum(pair_bits[tuple(sorted((a, b)))] for a in left for b in right)


def physical_distances(pair_bits):
    # Keep the induced extant adjacency throughout. A split changes no bits.
    # Toggling any two contemporaneous lineages costs one; splitting costs zero.
    full = 7
    masks = {
        split: [flip_mask(a, b, pair_bits) for a, b in combinations(live_clades(split), 2)]
        for split in range(full + 1)
    }
    unseen = 255
    dist = [bytearray([unseen]) * (1 << len(pair_bits)) for _ in range(full + 1)]
    dist[0][0] = 0
    queue = deque([(0, 0)])
    while queue:
        split, network = queue.popleft()
        cost = dist[split][network]
        for family in range(3):
            later = split | (1 << family)
            if split != later and cost < dist[later][network]:
                dist[later][network] = cost
                queue.appendleft((later, network))
        for mask in masks[split]:
            changed = network ^ mask
            if cost + 1 < dist[split][changed]:
                dist[split][changed] = cost + 1
                queue.append((split, changed))
    return dist[full]


def ordering_cost(network, pair_bits):
    fixed = sum(bool(network & pair_bits[family_leaves(i)]) for i in range(3))
    preferences = []
    for i, j in combinations(range(3), 2):
        block = sum(
            int(bool(network & pair_bits[a, b])) << (2 * u + v)
            for u, a in enumerate(family_leaves(i))
            for v, b in enumerate(family_leaves(j))
        )
        if block in (3, 12):
            preferences.append((i, j))
        if block in (5, 10):
            preferences.append((j, i))
        if block:
            fixed += 2 if block in (6, 9) or block.bit_count() == 3 else 1
    return fixed + min(
        sum(order.index(u) > order.index(v) for u, v in preferences)
        for order in permutations(range(3))
    )


if __name__ == "__main__":
    bits = leaf_pairs()
    for network, distance in enumerate(physical_distances(bits)):
        predicted = ordering_cost(network, bits)
        if predicted != distance:
            raise AssertionError((network, predicted, distance))
    print("All 32,768 undirected networks on three labeled cherries agree.")
