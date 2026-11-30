#!/usr/bin/env python3
"""Exact cherry counts in a rooted RF ball, with witnessing trees and null tests.

Rooted RF here is the symmetric difference of nontrivial rooted clade sets.
The --radius argument counts deleted clades, i.e. one half of rooted RF.
Python implementation is independently tested; it is not extracted Lean code.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import json
import re


def is_leaf(tree):
    return not isinstance(tree, tuple)


def leaves(tree):
    if is_leaf(tree):
        return frozenset((tree,))
    return leaves(tree[0]) | leaves(tree[1])


def cherries(tree):
    if is_leaf(tree):
        return 0
    return cherries(tree[0]) + cherries(tree[1]) + int(
        is_leaf(tree[0]) and is_leaf(tree[1]))


def clusters(tree):
    """Nontrivial proper rooted clusters; root and singleton clusters omitted."""
    def visit(t):
        if is_leaf(t):
            return frozenset((t,)), set()
        a, ac = visit(t[0])
        b, bc = visit(t[1])
        return a | b, ac | bc | {a | b}
    taxa, result = visit(tree)
    result.discard(taxa)
    return frozenset(result)


def half_rf(first, second):
    if leaves(first) != leaves(second):
        raise ValueError("Trees must have the same distinct leaf labels.")
    return len(clusters(first) - clusters(second))


def parse_newick(text):
    """Read a binary, unweighted Newick topology; ignore optional branch lengths."""
    tokens = re.findall(r"[(),;]|[^(),;\s]+", text)
    position = 0
    seen = set()
    def parse():
        nonlocal position
        if position >= len(tokens):
            raise ValueError("Unexpected end of Newick input")
        token = tokens[position]
        position += 1
        if token != "(":
            if token in (",", ")", ";"):
                raise ValueError("Expected a leaf")
            label = token.split(":", 1)[0]
            if not label or label in seen:
                raise ValueError("Leaf labels must be nonempty and distinct")
            seen.add(label)
            return label
        left = parse()
        if position >= len(tokens) or tokens[position] != ",":
            raise ValueError("Expected a binary node")
        position += 1
        right = parse()
        if position >= len(tokens) or tokens[position] != ")":
            raise ValueError("Only binary rooted trees are supported")
        position += 1
        if position < len(tokens) and tokens[position] not in (",", ")", ";"):
            position += 1  # optional internal label / branch length
        return left, right
    tree = parse()
    if position < len(tokens) and tokens[position] == ";":
        position += 1
    if position != len(tokens):
        raise ValueError("Extra text after the tree")
    return tree


def newick(tree):
    if is_leaf(tree):
        return str(tree)
    return "(" + newick(tree[0]) + "," + newick(tree[1]) + ")"


def assemble(forest, extra_cherries):
    """Realize the complete local feasibility interval, with actual subtrees."""
    singles = [t for t in forest if is_leaf(t)]
    blocks = [t for t in forest if not is_leaf(t)]
    s, t, a = len(singles), len(blocks), extra_cherries
    if s + t < 2 or 2 * a > s or (t == 0 and a == 0):
        raise ValueError("Inadmissible local refinement profile")
    units = [(singles[2 * i], singles[2 * i + 1]) for i in range(a)] + blocks
    result = units[0]
    for unit in units[1:]:
        result = result, unit
    for singleton in singles[2 * a:]:
        result = result, singleton
    return result


def cherry_ball(tree, radius):
    """Return every feasible count and one witnessing binary tree for that count.

    Open state: (singleton frontier items, nonleaf frontier blocks,
                 cherries already inside blocks, charged contractions).
    A charged contraction may be recreated in a later refinement, so actual
    half-RF is at most the charge; filtering by charge still gives the exact ball.
    """
    if radius < 0:
        raise ValueError("The radius must be nonnegative")
    if is_leaf(tree):
        return {0: tree}
    radius = min(radius, len(leaves(tree)) - 2)

    @lru_cache(None)
    def visit(t, root=False):
        if is_leaf(t):
            return {(1, 0, 0, 0): (t,)}
        result = {}
        for (sl, tl, cl, dl), fl in visit(t[0]).items():
            for (sr, tr, cr, dr), fr in visit(t[1]).items():
                s, b, c, d = sl + sr, tl + tr, cl + cr, dl + dr
                if d > radius:
                    continue
                forest = fl + fr
                if not root and d < radius:
                    result.setdefault((s, b, c, d + 1), forest)
                minimum = int(b == 0)
                for a in range(minimum, s // 2 + 1):
                    state = (0, 1, c + a, d)
                    if state not in result:
                        result[state] = (assemble(forest, a),)
        return result

    answer = {}
    for (s, t, c, d), forest in visit(tree, True).items():
        assert (s, t) == (0, 1) and len(forest) == 1 and d <= radius
        answer.setdefault(c, forest[0])
    return answer


def null_distribution(n, model="yule"):
    """Exact classical rooted Yule or rooted PDA cherry law."""
    if n < 1 or model not in ("yule", "pda"):
        raise ValueError("Need n >= 1 and model yule or pda")
    if n == 1:
        return {0: Fraction(1)}
    law = {1: Fraction(1)}
    for m in range(2, n):
        updated = {}
        for c, mass in law.items():
            denominator = m if model == "yule" else 2 * m - 1
            same = 2 * c if model == "yule" else m + 2 * c - 1
            updated[c] = updated.get(c, Fraction(0)) + mass * Fraction(same, denominator)
            increment = m - 2 * c
            if increment:
                updated[c + 1] = updated.get(c + 1, Fraction(0)) + mass * Fraction(increment, denominator)
        law = updated
    return law


def pvalues(law, count):
    """Lower, upper, and two-sided probability-ordering exact p-values."""
    mass = law.get(count, Fraction(0))
    return {
        "lower": sum((v for c, v in law.items() if c <= count), Fraction(0)),
        "upper": sum((v for c, v in law.items() if c >= count), Fraction(0)),
        "two_sided": sum((v for v in law.values() if v <= mass), Fraction(0)),
    }


def robust_test(tree, radius, model="yule", coverage_failure=Fraction(0)):
    if not 0 <= coverage_failure <= 1:
        raise ValueError("coverage_failure must lie in [0,1]")
    witnesses = cherry_ball(tree, radius)
    law = null_distribution(len(leaves(tree)), model)
    scores = {c: pvalues(law, c) for c in witnesses}
    adjusted = {
        name: min(Fraction(1), coverage_failure + max(p[name] for p in scores.values()))
        for name in ("lower", "upper", "two_sided")
    }
    return {
        "leaves": len(leaves(tree)), "observed_cherries": cherries(tree),
        "deleted_clade_radius": radius, "rooted_rf_radius": 2 * radius,
        "possible_cherries": sorted(witnesses), "null_model": model,
        "coverage_failure_bound": str(coverage_failure),
        "adjusted_pvalues": {k: str(v) for k, v in adjusted.items()},
        "witnesses": {str(c): newick(t) + ";" for c, t in sorted(witnesses.items())},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--newick", required=True)
    parser.add_argument("--radius", type=int, default=0, help="deleted-clade radius (half rooted RF)")
    parser.add_argument("--model", choices=("yule", "pda"), default="yule")
    parser.add_argument("--coverage-failure", type=Fraction, default=Fraction(0))
    args = parser.parse_args()
    print(json.dumps(robust_test(parse_newick(args.newick), args.radius,
                                 args.model, args.coverage_failure), indent=2))


if __name__ == "__main__":
    main()
