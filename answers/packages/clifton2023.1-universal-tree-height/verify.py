#!/usr/bin/env python3
"""Recompute the 19-pattern obstruction and check the 28-leaf host directly."""
import ast
from functools import cache
from pathlib import Path

DEMANDS = (
    399, 457, 555, 621, 667, 672, 724, 743, 772, 778,
    783, 784, 787, 789, 790, 792, 829, 847, 849,
)

THIRTEEN = (850, 1123, 1194, 1223, 1280, 1298, 1300, 1380,
            1414, 1432, 1460, 1468, 1569, 1685, 1690)


def pattern_list(limit):
    """Global zero-based ranks, ordered by leaf number and daughter ranks."""
    children = [None]
    layers = [[] for _ in range(limit + 1)]
    layers[1] = [0]
    for size in range(2, limit + 1):
        for left_size in range(1, size // 2 + 1):
            right_size = size - left_size
            for left in layers[left_size]:
                for right in layers[right_size]:
                    if left_size == right_size and right < left:
                        continue
                    layers[size].append(len(children))
                    children.append((left, right))
    return children, layers


@cache
def leaves(tree):
    return 1 if tree == 0 else leaves(tree[0]) + leaves(tree[1])


@cache
def height(tree):
    return 0 if tree == 0 else 1 + max(height(tree[0]), height(tree[1]))


@cache
def displayed(target, host):
    if target == 0:
        return True
    if host == 0:
        return False
    a, b = target
    x, y = host
    return (displayed(target, x) or displayed(target, y)
            or (displayed(a, x) and displayed(b, y))
            or (displayed(b, x) and displayed(a, y)))


def obstruction(children, demands, budget):
    needed = set(demands)
    for rank in reversed(range(1, len(children))):
        if rank in needed:
            needed.update(children[rank])
    ranks = sorted(needed)
    assert ranks[0] == 0
    index = {rank: i for i, rank in enumerate(ranks)}
    required = sum(1 << index[rank] for rank in demands)
    # Projections store parent-pattern bits for which this side displays the
    # left or the right child. The tip has no children of its own.
    edges = [(1 << index[rank], 1 << index[children[rank][0]],
              1 << index[children[rank][1]]) for rank in ranks[1:]]

    def project(mask):
        left = sum(parent for parent, a, _ in edges if mask & a)
        right = sum(parent for parent, _, b in edges if mask & b)
        return mask, left, right

    rows = [[], [project(1)]]
    for size in range(2, budget + 1):
        candidates = set()
        for left_size in range(1, size // 2 + 1):
            for x, left_a, left_b in rows[left_size]:
                for y, right_a, right_b in rows[size - left_size]:
                    candidates.add(x | y | (left_a & right_b) | (left_b & right_a))
        assert all(mask & required != required for mask in candidates), size
        maximal = []
        for mask in sorted(candidates, key=int.bit_count, reverse=True):
            if not any(mask & other == mask for other in maximal):
                maximal.append(mask)
        rows.append([project(mask) for mask in maximal])
    sizes = [len(row) for row in rows[1:]]
    print(f"{len(demands)} demands, {len(ranks)} ranks, frontier sizes:", *sizes)
    return sizes


def main():
    children, layers = pattern_list(13)
    shapes = [0]
    for left, right in children[1:]:
        shapes.append((shapes[left], shapes[right]))
    assert len(layers[12]) == 451
    assert all(leaves(shapes[i]) == 12 for i in DEMANDS)
    text = Path(__file__).with_name("witness.nwk").read_text().strip()
    host = ast.literal_eval(text.removesuffix(";").replace("x", "0"))
    assert (leaves(host), height(host)) == (28, 11)
    assert all(displayed(shapes[i], host) for i in layers[12])
    print("Witness has 28 leaves, height 11, and displays all 451 target shapes.")
    host13 = ast.literal_eval(Path(__file__).with_name("witness13.nwk").read_text()
                              .strip().removesuffix(";").replace("x", "0"))
    assert (leaves(host13), height(host13), len(layers[13])) == (30, 12, 983)
    assert all(displayed(shapes[i], host13) for i in layers[13])
    print("The order-13 witness has 30 leaves, height 12, and displays all 983 shapes.")
    sizes = obstruction(children, DEMANDS, 27)
    assert sizes[-5:] == [1354, 750, 326, 104, 19]
    print("No host of at most 27 leaves displays the 19 required shapes.")

    assert height(shapes[850]) == 12 and leaves(shapes[793]) == 12
    obstruction(children, (*DEMANDS, 793, 850), 28)
    print("Every 28-leaf universal host has height exactly 11.")

    assert all(leaves(shapes[i]) == 13 for i in THIRTEEN)
    obstruction(children, THIRTEEN, 29)
    print("No host of at most 29 leaves displays the 15 order-13 demands.")


if __name__ == "__main__":
    main()
