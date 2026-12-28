#!/usr/bin/env python3
"""Exact pooled-maximum KR normalization on rationally weighted finite trees.

Python 3 standard library only. `python checks/algorithm.py input.json` prints an
exact maximizing assignment. Leaf counts are pooled individual counts; the pool
must contain 2*n individuals. Input uses leaf/edge/fork constructors, matching
the mathematical recurrence and Lean definitions. This is a research prototype.
"""

from __future__ import annotations

import json
import sys
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from typing import Union


@dataclass(eq=False)
class Leaf:
    count: int

    def __post_init__(self):
        if not isinstance(self.count, int) or self.count < 0:
            raise ValueError("leaf counts must be nonnegative integers")


@dataclass(eq=False)
class Edge:
    length: Fraction
    child: "Tree"

    def __post_init__(self):
        self.length = Fraction(self.length)
        if self.length < 0:
            raise ValueError("branch lengths must be nonnegative")


@dataclass(eq=False)
class Fork:
    left: "Tree"
    right: "Tree"


Tree = Union[Leaf, Edge, Fork]


def parse_tree(data) -> Tree:
    kind = data["type"]
    if kind == "leaf":
        return Leaf(data["count"])
    if kind == "edge":
        return Edge(Fraction(data["length"]), parse_tree(data["child"]))
    if kind == "fork":
        return Fork(parse_tree(data["left"]), parse_tree(data["right"]))
    raise ValueError(f"unknown tree constructor: {kind}")


def serialize(tree: Tree):
    if isinstance(tree, Leaf):
        return {"type": "leaf", "count": tree.count}
    if isinstance(tree, Edge):
        return {"type": "edge", "length": str(tree.length), "child": serialize(tree.child)}
    return {"type": "fork", "left": serialize(tree.left), "right": serialize(tree.right)}


def pooled_maximum(tree: Tree, budget: int | None = None):
    """Return exact maximum, maximizing leaf counts, and all cached score tables.

    A dictionary represents a table with only feasible budgets. Each fork uses
    max-plus convolution, and remembers one optimal split for backtracking.
    Arithmetic-operation bound: O(V * n**2); score storage O(V * n).
    Rational bit-operation cost also depends on count and branch-length sizes.
    """
    masses: dict[Tree, int] = {}

    def count(t):
        if isinstance(t, Leaf):
            result = t.count
        elif isinstance(t, Edge):
            result = count(t.child)
        else:
            result = count(t.left) + count(t.right)
        masses[t] = result
        return result

    total = count(tree)
    if budget is None:
        if total % 2:
            raise ValueError("equal-sample normalization requires an even pooled count")
        budget = total // 2
    if not isinstance(budget, int) or not 0 <= budget <= total:
        raise ValueError("budget must be an integer between zero and the pooled total")
    tables: dict[Tree, dict[int, Fraction]] = {}
    choices: dict[Tree, dict[int, int]] = {}

    def visit(t):
        if isinstance(t, Leaf):
            out = {k: Fraction(0) for k in range(min(t.count, budget) + 1)}
        elif isinstance(t, Edge):
            inner = visit(t.child)
            out = {k: val + t.length * abs(2 * k - masses[t.child])
                   for k, val in inner.items()}
        else:
            left, right = visit(t.left), visit(t.right)
            out, split = {}, {}
            for i, value_left in left.items():
                for j, value_right in right.items():
                    k = i + j
                    if k > budget:
                        continue
                    candidate = value_left + value_right
                    if k not in out or candidate > out[k]:
                        out[k], split[k] = candidate, i
            choices[t] = split
        tables[t] = out
        return out

    values = visit(tree)

    def trace(t, k):
        if isinstance(t, Leaf):
            return [k]
        if isinstance(t, Edge):
            return trace(t.child, k)
        i = choices[t][k]
        return trace(t.left, i) + trace(t.right, k - i)

    return values[budget], trace(tree, budget), tables


def cut_description(tree: Tree):
    """Independently flatten the tree into its capacity vector and edge cuts."""
    capacities, cuts = [], []

    def visit(t):
        if isinstance(t, Leaf):
            i = len(capacities)
            capacities.append(t.count)
            return (i,)
        if isinstance(t, Edge):
            leaves = visit(t.child)
            cuts.append((t.length, leaves))
            return leaves
        return visit(t.left) + visit(t.right)

    visit(tree)
    return capacities, cuts


def score_from_cuts(capacities, cuts, allocation):
    if len(allocation) != len(capacities) or any(
            not isinstance(x, int) or not 0 <= x <= c
            for x, c in zip(allocation, capacities)):
        raise ValueError("invalid allocation")
    return sum((length * abs(2 * sum(allocation[i] for i in side)
                             - sum(capacities[i] for i in side))
                for length, side in cuts), Fraction(0))


def all_scores(tree, budget):
    capacities, cuts = cut_description(tree)
    return [(x, score_from_cuts(capacities, cuts, x))
            for x in product(*(range(c + 1) for c in capacities)) if sum(x) == budget]


def normalize(tree, allocation):
    capacities, cuts = cut_description(tree)
    total = sum(capacities)
    if total == 0 or total % 2:
        raise ValueError("normalization requires a positive even pooled count")
    n = total // 2
    if sum(allocation) != n:
        raise ValueError("allocation must use half the pooled individuals")
    observed = score_from_cuts(capacities, cuts, allocation)
    largest, maximizer, _ = pooled_maximum(tree, n)
    return {"sample_size": n, "raw_kr": observed / n,
            "maximum_kr": largest / n,
            "normalized_kr": observed / largest if largest else Fraction(0),
            "maximizing_allocation": maximizer}


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python checks/algorithm.py input.json")
    with open(sys.argv[1]) as handle:
        source = json.load(handle)
    tree = parse_tree(source["tree"])
    result = normalize(tree, source["allocation"])
    print(json.dumps(result, default=str, indent=2))
