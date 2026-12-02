"""Enumerate small crossing-quartet hypergraphs and check both link theorems."""
from collections import deque
from functools import cache
from itertools import combinations, permutations
import json


@cache
def trees(n):
    if n == 3:
        return [((0, -1), (1, -1), (2, -1))]
    result = []
    for edges in trees(n - 1):
        for i, (a, b) in enumerate(edges):
            branch = 2 - n
            result.append(edges[:i] + edges[i + 1:] +
                          ((a, branch), (b, branch), (n - 1, branch)))
    return result


def adjacency(edges):
    adj = {vertex: [] for edge in edges for vertex in edge}
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    return adj


def distances(adj, n):
    paths = []
    for a in range(n):
        dist = {a: 0}
        pending = deque([a])
        while pending:
            x = pending.popleft()
            for y in adj[x]:
                if y not in dist:
                    dist[y] = dist[x] + 1
                    pending.append(y)
        paths.append(dist)
    return paths


def edge_sides(edges, adj, n):
    sides = []
    for a, b in edges:
        seen = {a}
        pending = [a]
        for x in pending:
            for y in adj[x]:
                if y not in seen and (x, y) != (a, b):
                    seen.add(y)
                    pending.append(y)
        sides.append(seen & set(range(n)))
    return sides


def quartet_profile(edges, n, fours):
    adj = adjacency(edges)
    dist = distances(adj, n)
    sides = edge_sides(edges, adj, n)
    low = high = 0
    for index, leaves in enumerate(fours):
        a, b, c, d = leaves
        pairings = [(b, c, d), (c, b, d), (d, b, c)]
        costs = [dist[a][p] + dist[q][r] for p, q, r in pairings]
        least = min(costs)
        assert costs.count(least) == 1
        quartet = costs.index(least)

        separated = set()
        for side in sides:
            selected = set(leaves) & side
            if len(selected) != 2:
                continue
            if a not in selected:
                selected = set(leaves) - selected
            partner = next(iter(selected - {a}))
            separated.add((b, c, d).index(partner))
        assert separated == {quartet}

        low |= (quartet & 1) << index
        high |= (quartet >> 1) << index
    return low, high


def realized(n):
    fours = list(combinations(range(n), 4))
    profiles = [quartet_profile(tree, n, fours) for tree in trees(n)]
    assert len(profiles) == len(set(profiles))
    masks = {0}
    for i, (left_lo, left_hi) in enumerate(profiles):
        for right_lo, right_hi in profiles[:i]:
            masks.add((left_lo ^ right_lo) | (left_hi ^ right_hi))
    return masks


def local_hull(n, allowed):
    """Enumerate masks whose deletions occur among allowed."""
    fours = list(combinations(range(n), 4))
    deletion_indices = [
        [i for i, edge in enumerate(fours) if vertex not in edge] for vertex in range(n)
    ]
    variables = sorted(range(len(fours)), key=lambda i: (n - 1 in fours[i], i))
    constraints = [[] for _ in fours]
    # Bit j of this large integer says that local mask j is still possible.
    for vertex, indices in enumerate(deletion_indices):
        for local_bit, global_bit in enumerate(indices):
            yes = sum(1 << code for code in allowed if code >> local_bit & 1)
            constraints[global_bit].append((vertex, yes))
    initial = sum(1 << code for code in allowed)

    def visit(index, mask, states):
        if index == len(fours):
            yield mask
            return
        bit = variables[index]
        for take in (False, True):
            updated = list(states)
            for vertex, positive in constraints[bit]:
                updated[vertex] &= positive if take else ~positive
                if not updated[vertex]:
                    break
            else:
                yield from visit(index + 1, mask | (take << bit), updated)

    return set(visit(0, 0, [initial] * n))


def orbit_representatives(masks, n):
    fours = list(combinations(range(n), 4))
    index = {edge: i for i, edge in enumerate(fours)}
    actions = [
        tuple(1 << index[tuple(sorted(order[v] for v in edge))] for edge in fours)
        for order in permutations(range(n))
    ]
    result = []
    remaining = set(masks)
    while remaining:
        representative = min(remaining)
        edges = [i for i in range(len(fours)) if representative >> i & 1]
        orbit = {sum(action[i] for i in edges) for action in actions}
        assert orbit <= masks
        remaining.difference_update(orbit)
        result.append(representative)
    return result


def project(mask, coordinates):
    return sum((mask >> old & 1) << new for new, old in enumerate(coordinates))


def permutation_graphs(n):
    pairs = list(combinations(range(n), 2))
    orders = [
        sum(1 << i for i, (a, b) in enumerate(pairs) if rank[a] < rank[b])
        for rank in permutations(range(n))
    ]
    return {first ^ second for first in orders for second in orders}


def partitions(n):
    if n == 0:
        yield ()
        return
    for prefix in partitions(n - 1):
        for part in range(2 + max(prefix, default=-1)):
            yield prefix + (part,)


def verify_links(n, masks):
    fours = list(combinations(range(n), 4))
    pair = {n - 2, n - 1}
    coordinates = [i for i, edge in enumerate(fours) if pair.issubset(edge)]
    expected = permutation_graphs(n - 2)
    assert {project(mask, coordinates) for mask in masks} == expected

    anchor = n - 1
    triples = list(combinations(range(n - 1), 3))
    coordinates = [i for i, edge in enumerate(fours) if anchor in edge]
    allowed_bits = sum(1 << i for i in coordinates)
    only_anchor = {project(mask, coordinates) for mask in masks if mask & ~allowed_bits == 0}
    from_partitions = {
        sum(1 << i for i, (a, b, c) in enumerate(triples)
            if len({part[a], part[b], part[c]}) == 3)
        for part in partitions(n - 1)
    }
    assert only_anchor == from_partitions
    return len(expected), len(only_anchor)


def main():
    results = {}
    previous = {0}
    for n in range(4, 8):
        masks = realized(n)
        local = local_hull(n, previous)
        assert masks <= local
        obstructions = local - masks
        reps = orbit_representatives(obstructions, n)
        permutation_count, anchor_count = verify_links(n, masks)
        results[str(n)] = {
            "trees": len(trees(n)),
            "realizable": len(masks),
            "realizable_deletions": len(local),
            "labelled_minimal_obstructions": len(obstructions),
            "unlabelled_minimal_obstructions": len(reps),
            "representatives": reps,
            "pair_links": permutation_count,
            "single_anchor_hypergraphs": anchor_count,
        }
        previous = masks
    assert [v["unlabelled_minimal_obstructions"] for v in results.values()] == [0, 2, 7, 17]
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
