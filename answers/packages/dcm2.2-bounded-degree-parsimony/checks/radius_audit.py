#!/usr/bin/env python3
"""Independent radius/unary audit using explicit ancestral assignments, not Fitch.

All internal binary-state assignments are enumerated once for each literal
adjacency tree. Their internal-edge costs and induced leaf-state masks then
evaluate every character exactly. This is supplementary finite evidence;
OPR/Radius.lean proves the unrestricted theorems.
"""

from itertools import combinations, product
from random import Random

from ancestral_audit import tree


def leaf_index(leaf):
    if leaf[0] == "left":
        return 0
    if leaf[0] == "right":
        return 1
    _, variable, side, copy = leaf
    return 2 + 4 * variable + 2 * side + copy


def ancestral_table(topology):
    """Enumerate all ancestral states and retain exact changed-edge costs."""
    internal_edges, leaf_edges = [], []
    count = 0

    def visit(subtree, parent=None):
        nonlocal count
        if isinstance(subtree[0], str):
            assert parent is not None
            leaf_edges.append((parent, leaf_index(subtree)))
            return
        vertex = count
        count += 1
        if parent is not None:
            internal_edges.append((parent, vertex))
        for child in subtree:
            visit(child, vertex)

    visit(topology)
    costs = {}
    for states in range(1 << count):
        internal_cost = sum(
            ((states >> u) ^ (states >> v)) & 1 for u, v in internal_edges
        )
        induced_leaves = sum(((states >> u) & 1) << v for u, v in leaf_edges)
        costs[induced_leaves] = min(costs.get(induced_leaves, count + 1), internal_cost)
    return tuple(costs.items())


def ancestral_score(table, character):
    return min(cost + (character ^ leaves).bit_count() for leaves, cost in table)


def background(n):
    return 2 + sum(1 << (2 + 4 * v + 2 * side + 1) for v in range(n) for side in (0, 1))


def active_variables(n, character):
    def bit(index):
        return (character >> index) & 1

    return tuple(
        v for v in range(n)
        if all(bit(2 + 4 * v + 2 * side) == bit(3 + 4 * v + 2 * side) for side in (0, 1))
    )


def characters(n):
    if n <= 2:
        return range(1 << (4 * n + 2))
    reference = background(n)
    return [
        reference ^ sum(1 << bit for bit in flips)
        for size in range(4)
        for flips in combinations(range(4 * n + 2), size)
    ]


def main():
    random = Random(20261129)
    pair_count = 0
    profile_count = 0
    unary_count = 0
    for n in range(4):
        modes = tuple(product(range(3), repeat=n))
        tables = {mode: ancestral_table(tree(n, mode)) for mode in modes}
        data = {}
        accepted = []
        for character in characters(n):
            active = active_variables(n, character)
            distance = (character ^ background(n)).bit_count()
            assert 2 * len(active) <= distance
            if distance <= 3:
                assert len(active) <= 1
            scores = {mode: ancestral_score(table, character) for mode, table in tables.items()}
            pair_count += len(modes)
            for mode in modes:
                representative = tuple(mode[v] if v in active else 2 for v in range(n))
                assert scores[mode] == scores[representative]
            if len(active) <= 1:
                owner = active[0] if active else None
                row = tuple(scores[(m,) * n] for m in range(3))
                for mode in modes:
                    assert scores[mode] == row[mode[owner] if owner is not None else 2]
                data[character] = (owner, row, scores)
                accepted.append(character)
                unary_count += 1

        for _ in range(100):
            profile = [random.choice(accepted) for _ in range(random.randrange(9))]
            constant = 0
            buckets = [[0, 0, 0] for _ in range(n)]
            for character in profile:
                owner, row, _ = data[character]
                if owner is None:
                    constant += row[2]
                else:
                    for m in range(3):
                        buckets[owner][m] += row[m]
            optimum_mode = tuple(min(range(3), key=lambda m: bucket[m]) for bucket in buckets)
            optimum = constant + sum(min(bucket) for bucket in buckets)
            for mode in modes:
                actual = sum(data[character][2][mode] for character in profile)
                compiled = constant + sum(buckets[v][mode[v]] for v in range(n))
                assert actual == compiled
                assert optimum <= actual
            assert optimum == sum(data[character][2][optimum_mode] for character in profile)
            profile_count += 1

    print(
        f"PASS: {pair_count:,} arbitrary character/refinement pairs; "
        f"{unary_count:,} unary characters; {profile_count} profile optima. "
        "All binary characters for n<=2 and every radius<=3 character for n=3; "
        "all internal-state assignments, no Fitch recurrence."
    )


if __name__ == "__main__":
    main()
