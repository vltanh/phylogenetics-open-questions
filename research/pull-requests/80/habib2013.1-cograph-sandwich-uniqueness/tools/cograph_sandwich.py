#!/usr/bin/env python3
"""Cograph sandwich uniqueness with constructive minimal witnesses.

The feasibility oracle is the classical union/join recursion.  The surrounding
core and self-reduction algorithms are described in docs/paper.pdf.  This is a
checked Python prototype, not code extracted from Lean.

Input: {"n": 4, "required": [[0,1],[1,2],[2,3]], "allowed": [...]}
Omit "allowed" to allow every edge.  Vertices have fixed labels 0,...,n-1.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import combinations
import json
from pathlib import Path
from typing import Iterable

Edge = tuple[int, int]
Edges = frozenset[Edge]


def edge_set(n: int, items: Iterable[Iterable[int]]) -> Edges:
    result = set()
    for item in items:
        pair = tuple(item)
        if len(pair) != 2:
            raise ValueError("Every edge must have two endpoints.")
        a, b = pair
        if not isinstance(a, int) or not isinstance(b, int):
            raise ValueError("Endpoints must be integers.")
        if not 0 <= a < n or not 0 <= b < n or a == b:
            raise ValueError("Edges must join two distinct vertices in 0,...,n-1.")
        result.add((min(a, b), max(a, b)))
    return frozenset(result)


def components(vertices: tuple[int, ...], edges: Edges) -> list[tuple[int, ...]]:
    adj = {v: [] for v in vertices}
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    unseen = set(vertices)
    answer = []
    while unseen:
        seed = min(unseen)
        unseen.remove(seed)
        stack = [seed]
        part = [seed]
        while stack:
            for w in adj[stack.pop()]:
                if w in unseen:
                    unseen.remove(w)
                    stack.append(w)
                    part.append(w)
        answer.append(tuple(sorted(part)))
    return answer


def completion(n: int, required: Edges, allowed: Edges) -> Edges | None:
    """Return a cograph H with required <= H <= allowed, or None.

    At a recursive node, disconnect the required graph if possible.  Otherwise
    disconnect the forbidden graph and join the resulting subgraphs.  If both
    graphs are connected on at least two vertices, no cograph completion exists.
    """
    if not required <= allowed:
        return None

    def visit(vertices: tuple[int, ...], lo: Edges, hi: Edges) -> Edges | None:
        if len(vertices) < 2:
            return frozenset()
        parts = components(vertices, lo)
        join = len(parts) == 1
        if join:
            forbidden = frozenset(combinations(vertices, 2)) - hi
            parts = components(vertices, forbidden)
            if len(parts) == 1:
                return None
        block_of = {v: i for i, part in enumerate(parts) for v in part}
        block_lo = [set() for _ in parts]
        block_hi = [set() for _ in parts]
        for edge in lo:
            a, b = edge
            if block_of[a] == block_of[b]:
                block_lo[block_of[a]].add(edge)
        for edge in hi:
            a, b = edge
            if block_of[a] == block_of[b]:
                block_hi[block_of[a]].add(edge)
        result: set[Edge] = set()
        for i, part in enumerate(parts):
            sub = visit(part, frozenset(block_lo[i]), frozenset(block_hi[i]))
            if sub is None:
                return None
            result.update(sub)
        if join:
            result.update(e for e in combinations(vertices, 2)
                          if block_of[e[0]] != block_of[e[1]])
        return frozenset(result)

    return visit(tuple(range(n)), required, allowed)


def is_cograph(n: int, edges: Edges) -> bool:
    # Recognition is not charged as an existence-oracle call.
    return completion(n, edges, edges) is not None


@dataclass
class Oracle:
    n: int
    calls: int = 0

    def __call__(self, required: Edges, allowed: Edges) -> bool:
        self.calls += 1
        return completion(self.n, required, allowed) is not None


def minimal_completion(oracle: Oracle, required: Edges, allowed: Edges) -> Edges:
    """Requires feasibility. Delete a bound edge only if feasibility survives."""
    current = allowed
    for edge in sorted(allowed - required):
        smaller = current - {edge}
        if oracle(required, smaller):
            current = smaller
    return current


def classify(n: int, required: Edges, allowed: Edges,
             witnesses: bool = True) -> dict:
    if n < 0:
        raise ValueError("n must be nonnegative")
    universe = frozenset(combinations(range(n), 2))
    if not required <= universe or not allowed <= universe:
        raise ValueError("The edge sets must be simple canonical graphs on 0,...,n-1.")
    oracle = Oracle(n)
    q = len(allowed - required)
    result = {"n": n, "optional_edges": q}
    if not oracle(required, allowed):
        result.update(status="infeasible", oracle_calls=oracle.calls)
        return result

    forced = set(required)
    for edge in sorted(allowed - required):
        if not oracle(required, allowed - {edge}):
            forced.add(edge)
    core = frozenset(forced)
    result["core"] = sorted(core)
    if is_cograph(n, core):
        result.update(status="unique_minimal", minimal=sorted(core))
    else:
        result["status"] = "multiple_minimal"
        if witnesses:
            first = minimal_completion(oracle, required, allowed)
            edge = min(first - core)
            second = minimal_completion(oracle, required, allowed - {edge})
            result.update(first_minimal=sorted(first), second_minimal=sorted(second),
                          distinguishing_edge=edge)
    result["oracle_calls"] = oracle.calls
    result["oracle_call_bound"] = 3 * q + 1 if witnesses else q + 1
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON graph-sandwich instance")
    parser.add_argument("--no-witnesses", action="store_true",
                        help="Classify only, using at most q+1 oracle calls")
    args = parser.parse_args()
    instance = json.loads(args.input.read_text())
    n = instance["n"]
    if not isinstance(n, int) or isinstance(n, bool) or n < 0:
        raise ValueError("n must be a nonnegative integer")
    required = edge_set(n, instance.get("required", []))
    allowed = edge_set(n, instance.get("allowed", combinations(range(n), 2)))
    print(json.dumps(classify(n, required, allowed, not args.no_witnesses), indent=2))


if __name__ == "__main__":
    main()
