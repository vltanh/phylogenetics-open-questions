#!/usr/bin/env python3
"""Exact width/height optimization and an actual rooted binary witness.

All arithmetic is integral or Fraction arithmetic.  The mutable constructor
uses one queue insertion per newly created vertex; it never enumerates shapes.
"""
from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
import json


@dataclass(eq=False)
class Node:
    left: Node | None = None
    right: Node | None = None

    @property
    def leaf(self) -> bool:
        return self.left is None


def level_cost(k: int, j: int) -> int:
    if not 0 <= j <= 1 << k:
        raise ValueError("frontier exceeds the binary level capacity")
    return 2 * j + ((1 << k) - j).bit_count()


def capacity(h: int, k: int, j: int) -> int:
    if not 0 <= k < h:
        raise ValueError("frontier parent depth must satisfy 0 <= k < h")
    return (1 << k) + ((1 << (h - k)) - 1) * j


def feasible(n: int, h: int, d: int, width: int) -> bool:
    if not (1 <= d <= h and width > 0 and width % 2 == 0):
        return False
    k, j = d - 1, width // 2
    return j <= 1 << k and (
        level_cost(k, j) + h - d <= n <= capacity(h, k, j)
    )


def greedy(k: int, budget: int) -> int:
    """The Mersenne-cost bit greedy algorithm credited to question .48."""
    if budget < 0:
        raise ValueError("negative greedy budget")
    value = 0
    for i in range(k - 1, -1, -1):
        cost = (1 << (i + 1)) - 1
        if cost <= budget:
            value += 1 << i
            budget -= cost
    return value


def ratio_optimum(n: int) -> tuple[Fraction, int, int]:
    if n < 2:
        raise ValueError("the ratio is considered for n >= 2")
    h = (n - 1).bit_length()
    k = h - 1
    width = 2 * (1 + greedy(k, n - k - 2))
    return Fraction(width, h), h, width


def fixed_height_optimum(n: int, h: int) -> tuple[int, int]:
    """Return (maximum width, an attaining depth) at exact height h.

    For each of h levels, binary-search the increasing lower frontier budget
    and then test the independent upper capacity.  O(h log n) budget queries.
    """
    if not (1 <= h and h + 1 <= n <= 1 << h):
        raise ValueError("no rooted binary tree has this leaf count and height")
    best = (0, 0)
    for k in range(h):
        budget = n - (h - k - 1)
        left, right = 1, min(1 << k, n // 2)
        winner = 0
        while left <= right:
            mid = (left + right) // 2
            if level_cost(k, mid) <= budget:
                winner = mid
                left = mid + 1
            else:
                right = mid - 1
        if winner and n <= capacity(h, k, winner):
            best = max(best, (2 * winner, k + 1))
    assert best[0] > 0
    return best


def perfect(h: int) -> Node:
    root = Node()
    queue = deque([(root, 0)])
    while queue:
        node, d = queue.popleft()
        if d < h:
            node.left, node.right = Node(), Node()
            queue.append((node.left, d + 1))
            queue.append((node.right, d + 1))
    return root


def minimal_frontier(k: int, j: int) -> Node:
    """Actual minimum-leaf frontier from the credited .48 construction."""
    root = Node()
    work = [(root, k, j)]
    while work:
        node, level, live = work.pop()
        if live == 0:
            continue
        node.left, node.right = Node(), Node()
        if level == 0:
            assert live == 1
        else:
            half = 1 << (level - 1)
            if live <= half:
                work.append((node.left, level - 1, live))
            else:
                node.left = perfect(level)
                work.append((node.right, level - 1, live - half))
    return root


def stats(root: Node) -> tuple[int, int, tuple[int, ...]]:
    levels: list[int] = []
    leaves = 0
    queue = deque([(root, 0)])
    while queue:
        node, d = queue.popleft()
        if d == len(levels):
            levels.append(0)
        levels[d] += 1
        if node.leaf:
            assert node.right is None
            leaves += 1
        else:
            assert node.right is not None
            queue.append((node.left, d + 1))
            queue.append((node.right, d + 1))
    return leaves, len(levels) - 1, tuple(levels)


def construct(n: int, h: int, d: int, width: int) -> Node:
    """Construct every feasible parameter tuple in O(n) vertex operations."""
    if not feasible(n, h, d, width):
        raise ValueError("infeasible leaf/height/frontier specification")
    k, j = d - 1, width // 2
    root = minimal_frontier(k, j)
    # Select a leaf at the cut and attach the shortest required deepest path.
    stack = [(root, 0)]
    endpoint = None
    while stack:
        node, depth = stack.pop()
        if depth == d:
            assert node.leaf
            endpoint = node
            break
        if not node.leaf:
            stack.append((node.right, depth + 1))
            stack.append((node.left, depth + 1))
    assert endpoint is not None
    for _ in range(h - d):
        endpoint.left, endpoint.right = Node(), Node()
        endpoint = endpoint.left
    initial = level_cost(k, j) + h - d
    available = deque()
    scan = [(root, 0)]
    while scan:
        node, depth = scan.pop()
        if node.leaf:
            if depth < h and depth != k:
                available.append((node, depth))
        else:
            scan.append((node.left, depth + 1))
            scan.append((node.right, depth + 1))
    for _ in range(n - initial):
        node, depth = available.popleft()
        node.left, node.right = Node(), Node()
        if depth + 1 < h and depth + 1 != k:
            available.append((node.left, depth + 1))
            available.append((node.right, depth + 1))
    return root


def newick(root: Node) -> str:
    # Stack-based serialization, including very tall caterpillars.
    out: list[str] = []
    stack: list[Node | str] = [root]
    leaf_number = 0
    while stack:
        item = stack.pop()
        if isinstance(item, str):
            out.append(item)
        elif item.leaf:
            leaf_number += 1
            out.append(f"t{leaf_number}")
        else:
            stack.extend([")", item.right, ",", item.left, "("])
    return "".join(out) + ";"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--height", type=int)
    parser.add_argument("--level", type=int, help="chosen positive depth")
    parser.add_argument("--width", type=int, help="positive even width at --level")
    parser.add_argument("--newick", action="store_true")
    args = parser.parse_args()
    ratio, min_height, maximum = ratio_optimum(args.n)
    h = args.height if args.height is not None else min_height
    if (args.level is None) != (args.width is None):
        parser.error("--level and --width must be supplied together")
    if args.level is not None:
        d, width = args.level, args.width
    elif args.height is not None:
        width, d = fixed_height_optimum(args.n, h)
    else:
        d, width = h, maximum
    root = construct(args.n, h, d, width)
    count, actual_height, profile = stats(root)
    data = {
        "leaves": count,
        "height": actual_height,
        "width_at_level": {"depth": d, "width": profile[d]},
        "maximum_width": max(profile),
        "ratio": str(Fraction(max(profile), actual_height)),
        "unrestricted_ratio_maximum": str(ratio),
        "profile": profile,
    }
    if args.newick:
        data["newick"] = newick(root)
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
