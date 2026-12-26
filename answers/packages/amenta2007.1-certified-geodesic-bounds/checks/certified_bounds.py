#!/usr/bin/env python3
"""Rational, independently replayable certificates for BHV distance bounds.

This is a checked research prototype, not extracted Lean code. See ../README.md.
Input is JSON with ``taxa``, ``mode`` (rooted/unrooted), and ``left``/``right``
edge lists. Each edge has a unique local ``id``, a ``side`` list, and a positive
rational ``length`` (a JSON integer or a string, e.g. "3/2"). Optional
``support`` lists blocks {"left": [ids], "right": [ids]} after free factors
are removed. The default is the cone path on the remaining coordinates.

Examples:
  python3 certified_bounds.py example.json --augmentations 1 > certificate.json
  python3 certified_bounds.py example.json --check certificate.json
"""
from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import json
from math import isqrt
from pathlib import Path
from typing import Any


def rational(value: Any) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, str, Fraction)):
        raise ValueError("Use integers or rational strings, not JSON floats")
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("Invalid rational number") from exc


@dataclass(frozen=True)
class Edge:
    name: str
    mask: int
    length: Fraction


@dataclass
class Prepared:
    mode: str
    full: int
    left: dict[str, Edge]
    right: dict[str, Edge]
    free_squared: Fraction
    blocks: list[tuple[list[str], list[str]]]

    def compatible(self, a: int, b: int) -> bool:
        if self.mode == "rooted":
            return (a & b) in (0, a, b)
        return any(x == 0 for x in (
            a & b, a & (self.full ^ b), (self.full ^ a) & b,
            (self.full ^ a) & (self.full ^ b)))


def prepare(problem: dict[str, Any], support: Any = None) -> Prepared:
    taxa = problem.get("taxa")
    if not isinstance(taxa, list) or len(taxa) < 2:
        raise ValueError("taxa must list at least two distinct labels")
    if not all(isinstance(t, str) for t in taxa) or len(set(taxa)) != len(taxa):
        raise ValueError("Taxon labels must be distinct strings")
    mode = problem.get("mode", "unrooted")
    if mode not in ("rooted", "unrooted"):
        raise ValueError("mode must be rooted or unrooted")
    full = (1 << len(taxa)) - 1
    bits = {t: 1 << i for i, t in enumerate(taxa)}
    p = Prepared(mode, full, {}, {}, Fraction(0), [])

    def read_edges(rows: Any) -> dict[str, Edge]:
        if not isinstance(rows, list):
            raise ValueError("Both trees must be edge lists")
        result: dict[str, Edge] = {}
        seen: set[int] = set()
        for row in rows:
            if not isinstance(row, dict):
                raise ValueError("An edge must be an object")
            name, side = row.get("id"), row.get("side")
            if not isinstance(name, str) or name in result:
                raise ValueError("Edge ids must be distinct strings within each tree")
            if not isinstance(side, list) or not all(isinstance(x, str) for x in side):
                raise ValueError("An edge side must be a list of taxon labels")
            if len(side) != len(set(side)) or any(x not in bits for x in side):
                raise ValueError("An edge side repeats or contains an unknown taxon")
            mask = sum(bits[x] for x in side)
            if mask == 0 or mask == full:
                raise ValueError("Each edge side must be a nonempty proper subset")
            if mode == "unrooted":
                mask = min(mask, full ^ mask)
            if mask in seen:
                raise ValueError("A tree contains the same split/cluster twice")
            length = rational(row.get("length"))
            if length <= 0:
                raise ValueError("Omit zero edges; all supplied lengths must be positive")
            result[name] = Edge(name, mask, length)
            seen.add(mask)
        if any(not p.compatible(a.mask, b.mask)
               for a, b in combinations(result.values(), 2)):
            raise ValueError("A supplied tree contains incompatible splits/clusters")
        return result

    all_left = read_edges(problem.get("left"))
    all_right = read_edges(problem.get("right"))
    lm = {e.mask: e.length for e in all_left.values()}
    rm = {e.mask: e.length for e in all_right.values()}
    common = set(lm) & set(rm)
    # A coordinate compatible with every endpoint coordinate is a free Euclidean
    # factor of their orthant subcomplex. Keeping it independent is always valid.
    free = common | {a for a in lm if all(p.compatible(a, b) for b in rm)}
    free |= {b for b in rm if all(p.compatible(a, b) for a in lm)}
    p.free_squared = sum(((lm.get(e, 0) - rm.get(e, 0)) ** 2 for e in free), Fraction(0))
    p.left = {k: e for k, e in all_left.items() if e.mask not in free}
    p.right = {k: e for k, e in all_right.items() if e.mask not in free}
    if support is None:
        support = problem.get("support")
    if support is None:
        support = ([{"left": sorted(p.left), "right": sorted(p.right)}]
                   if p.left or p.right else [])
    if not isinstance(support, list):
        raise ValueError("support must be a list of blocks")
    left_flat: list[str] = []
    right_flat: list[str] = []
    for block in support:
        if not isinstance(block, dict):
            raise ValueError("A support block must be an object")
        left, right = block.get("left"), block.get("right")
        if (not isinstance(left, list) or not isinstance(right, list)
                or not left or not right
                or not all(isinstance(k, str) for k in left + right)):
            raise ValueError("Both sides of each support block must be nonempty id lists")
        left_flat += left
        right_flat += right
        p.blocks.append((left, right))
    if (len(left_flat) != len(set(left_flat)) or set(left_flat) != set(p.left)
            or len(right_flat) != len(set(right_flat)) or set(right_flat) != set(p.right)):
        raise ValueError("Support must partition exactly the nonfree coordinates")
    for i, (a, b) in enumerate(p.blocks):
        for earlier_a, earlier_b in p.blocks[:i]:
            if any(not p.compatible(p.left[x].mask, p.right[y].mask)
                   for x in a for y in earlier_b):
                raise ValueError("Support violates compatibility condition P1")
        if i:
            prev_a, prev_b = p.blocks[i - 1]
            if norm_squared(p.left, prev_a) * norm_squared(p.right, b) > (
                    norm_squared(p.left, a) * norm_squared(p.right, prev_b)):
                raise ValueError("Support norm ratios violate condition P2")
    return p


def norm_squared(edges: dict[str, Edge], ids: list[str]) -> Fraction:
    return sum((edges[i].length ** 2 for i in ids), Fraction(0))


def partial_flow(p: Prepared, a: list[str], b: list[str], limit: int | None) -> dict[str, Any]:
    """Edmonds--Karp, stopped after at most limit augmentations; all exact."""
    aa, bb = norm_squared(p.left, a), norm_squared(p.right, b)
    source, sink = ("source", ""), ("sink", "")
    adj: dict[tuple[str, str], list[tuple[str, str]]] = {}
    residual: dict[tuple[tuple[str, str], tuple[str, str]], Fraction] = {}

    def add(u: tuple[str, str], v: tuple[str, str], cap: Fraction) -> None:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
        residual[u, v], residual[v, u] = cap, Fraction(0)

    for x in a:
        add(source, ("left", x), p.left[x].length ** 2 / aa)
    pairs = [(x, y) for x in a for y in b
             if not p.compatible(p.left[x].mask, p.right[y].mask)]
    for x, y in pairs:
        add(("left", x), ("right", y), Fraction(1))
    for y in b:
        add(("right", y), sink, p.right[y].length ** 2 / bb)
    augmentations = 0
    while limit is None or augmentations < limit:
        parent: dict[tuple[str, str], tuple[str, str] | None] = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v in adj.get(u, []):
                if v not in parent and residual[u, v] > 0:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            break
        path = []
        v = sink
        while v != source:
            u = parent[v]
            assert u is not None
            path.append((u, v))
            v = u
        amount = min(residual[edge] for edge in path)
        for u, v in path:
            residual[u, v] -= amount
            residual[v, u] += amount
        augmentations += 1
    flow = [[x, y, str(1 - residual[("left", x), ("right", y)])]
            for x, y in pairs if residual[("left", x), ("right", y)] < 1]
    return {"left": a, "right": b, "flow": flow, "augmentations": augmentations}


def check_flow(p: Prepared, block: dict[str, Any]) -> Fraction:
    a, b = block["left"], block["right"]
    aa, bb = norm_squared(p.left, a), norm_squared(p.right, b)
    rows = {x: Fraction(0) for x in a}
    cols = {y: Fraction(0) for y in b}
    seen: set[tuple[str, str]] = set()
    flow = block.get("flow")
    if not isinstance(flow, list):
        raise ValueError("Each certificate block must list its flow")
    for item in flow:
        if not isinstance(item, list) or len(item) != 3:
            raise ValueError("A flow item must have left id, right id, amount")
        x, y, raw = item
        if not isinstance(x, str) or not isinstance(y, str) or x not in rows or y not in cols:
            raise ValueError("Flow uses an edge outside its support block")
        q = rational(raw)
        if q < 0 or (x, y) in seen:
            raise ValueError("Flow must be nonnegative and list each pair at most once")
        if p.compatible(p.left[x].mask, p.right[y].mask):
            raise ValueError("Flow must be supported on incompatible edge pairs")
        rows[x] += q
        cols[y] += q
        seen.add((x, y))
    if any(rows[x] > p.left[x].length ** 2 / aa for x in a):
        raise ValueError("Flow exceeds a row capacity")
    if any(cols[y] > p.right[y].length ** 2 / bb for y in b):
        raise ValueError("Flow exceeds a column capacity")
    return sum(rows.values(), Fraction(0))


def sqrt_bracket(q: Fraction, digits: int) -> tuple[Fraction, Fraction]:
    """Closed rational enclosure of sqrt(q), width at most 10**(-digits)."""
    if q < 0 or not isinstance(digits, int) or not 0 <= digits <= 200:
        raise ValueError("Square-root input must be nonnegative; digits must be 0..200")
    scale = 10 ** digits
    k = isqrt(q.numerator * scale * scale // q.denominator)
    lo = Fraction(k, scale)
    hi = lo if lo * lo == q else Fraction(k + 1, scale)
    assert lo * lo <= q <= hi * hi
    return lo, hi


def decimal_exact(q: Fraction, digits: int) -> str:
    """Format an exact grid point returned by sqrt_bracket, without float."""
    scaled = q * 10 ** digits
    if scaled.denominator != 1:
        raise ValueError("Value is not on the requested decimal grid")
    s = str(scaled.numerator).zfill(digits + 1)
    return s if digits == 0 else s[:-digits] + "." + s[-digits:]


def evaluate(p: Prepared, blocks: list[dict[str, Any]], digits: int) -> dict[str, Any]:
    base = p.free_squared
    lower_terms, upper_terms, gap_terms = [], [], []
    lower_sq, upper_sq = p.free_squared, p.free_squared
    totals = []
    for block in blocks:
        a, b = block["left"], block["right"]
        aa, bb = norm_squared(p.left, a), norm_squared(p.right, b)
        f = check_flow(p, block)
        totals.append(f)
        radicand = aa * bb
        rlo, rhi = sqrt_bracket(radicand, digits + 4 if digits <= 196 else 200)
        base += aa + bb
        lower_sq += aa + bb + 2 * f * rlo
        upper_sq += aa + bb + 2 * rhi
        lower_terms.append({"coefficient": str(2 * f), "radicand": str(radicand)})
        upper_terms.append({"coefficient": "2", "radicand": str(radicand)})
        gap_terms.append({"coefficient": str(2 * (1 - f)), "radicand": str(radicand)})
    distance_lo = sqrt_bracket(lower_sq, digits)[0]
    distance_hi = sqrt_bracket(upper_sq, digits)[1]
    ratio = None
    if lower_sq > 0:
        ratio = decimal_exact(sqrt_bracket(upper_sq / lower_sq, digits)[1], digits)
    return {
        "lower_squared": {"rational_part": str(base), "radicals": lower_terms},
        "upper_squared": {"rational_part": str(base), "radicals": upper_terms},
        "squared_gap": {"rational_part": "0", "radicals": gap_terms},
        "flow_values": [str(f) for f in totals],
        "exact_symbolic_distance": all(f == 1 for f in totals),
        "decimal_digits": digits,
        "distance_lower": decimal_exact(distance_lo, digits),
        "distance_upper": decimal_exact(distance_hi, digits),
        "upper_to_lower_ratio_at_most": ratio,
    }


def compute(problem: dict[str, Any], max_augmentations: int | None = None,
            digits: int = 20) -> dict[str, Any]:
    if max_augmentations is not None and (
            isinstance(max_augmentations, bool) or not isinstance(max_augmentations, int)
            or max_augmentations < 0):
        raise ValueError("Augmentation limit must be a nonnegative integer")
    p = prepare(problem)
    blocks = [partial_flow(p, a, b, max_augmentations) for a, b in p.blocks]
    result = {"version": 1, "certificate": {
        "free_squared": str(p.free_squared), "blocks": blocks},
        "bounds": evaluate(p, blocks, digits)}
    verify_certificate(problem, result)
    return result


def verify_certificate(problem: dict[str, Any], result: dict[str, Any]) -> dict[str, Any]:
    """Replay only; never trust the claimed totals or numerical bounds."""
    if result.get("version") != 1:
        raise ValueError("Unsupported certificate version")
    certificate = result.get("certificate", {})
    blocks = certificate.get("blocks")
    if not isinstance(blocks, list):
        raise ValueError("Certificate must contain blocks")
    p = prepare(problem, blocks)
    if rational(certificate.get("free_squared")) != p.free_squared:
        raise ValueError("Incorrect free-coordinate squared distance")
    claimed = result.get("bounds", {})
    digits = claimed.get("decimal_digits")
    if not isinstance(digits, int) or isinstance(digits, bool) or not 0 <= digits <= 200:
        raise ValueError("Invalid decimal precision")
    checked = evaluate(p, blocks, digits)
    if claimed != checked:
        raise ValueError("Claimed bounds do not match the replayed certificate")
    return checked


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--augmentations", type=int, default=None,
                        help="maximum augmentations per block (default: full maxflow)")
    parser.add_argument("--digits", type=int, default=20)
    parser.add_argument("--check", type=Path, help="replay an existing certificate")
    args = parser.parse_args()
    try:
        problem = json.loads(args.input.read_text())
        if args.check:
            verify_certificate(problem, json.loads(args.check.read_text()))
            print("Certificate is valid for the supplied trees.")
        else:
            print(json.dumps(compute(problem, args.augmentations, args.digits), indent=2))
    except (ValueError, KeyError, TypeError, OSError) as exc:
        parser.exit(2, f"Invalid input or certificate: {exc}\n")


if __name__ == "__main__":
    main()
