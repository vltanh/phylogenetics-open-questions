"""Full-set optimizer for binary level-two networks and an exact weighted labeling."""

import argparse
import json
from collections import deque
from dataclasses import asdict, dataclass
from itertools import permutations
from math import comb, perm
from pathlib import Path

from triplet_dp import build, displayed_triplets, leaf, probe, tree


@dataclass(frozen=True)
class Line:
    slope: int
    intercept: int
    a: int
    b: int
    c: int

    def at(self, d: int) -> int:
        return self.intercept + self.slope * d


def line(a: int, q: int) -> Line:
    c = min(q, (a + 2 * q + 1) // 4)
    b = q - c
    return Line(a * q, c * (comb(a, 2) + a * b), a, b, c)


def dominated(left: Line, center: Line, right: Line) -> bool:
    return (left.intercept - center.intercept) * (right.slope - center.slope) >= (
        center.intercept - right.intercept
    ) * (center.slope - left.slope)


def hull(s: int) -> deque[Line]:
    """Increasing slopes with strictly increasing consecutive crossing points."""
    lines = deque()
    for i in range(s // 2 + 1):
        a, b = line(i, s - i), line(s - i, i)
        nxt = a if a.intercept >= b.intercept else b
        while len(lines) >= 2 and dominated(lines[-2], lines[-1], nxt):
            lines.pop()
        lines.append(nxt)
    return lines


def query(lines: deque[Line], d: int) -> Line:
    """Queries on the same deque must use nondecreasing sink sizes."""
    while len(lines) >= 2 and lines[0].at(d) <= lines[1].at(d):
        lines.popleft()
    return lines[0]


@dataclass(frozen=True)
class Solution:
    excess: list[int]
    links: list[Line | None]

    def count(self, n: int) -> int:
        return comb(n, 3) + self.excess[n]

    def plan(self, n: int) -> dict:
        stack = []
        while n > 2:
            step = self.links[n]
            assert step is not None
            stack.append(step)
            n -= step.a + step.b + step.c
        child = tree(n)
        for p in reversed(stack):
            sides = [[], []] + [[leaf() for _ in range(s)] for s in (p.a, p.b, p.c)]
            child = {"kind": "blob", "core": 1, "sides": sides, "sinks": [child]}
        return child

    def positions(self, n: int) -> list[tuple[int, int, int]]:
        slots = []
        depth = 0
        while n > 2:
            p = self.links[n]
            assert p is not None
            for side, length in enumerate((p.a, p.b, p.c), 2):
                slots.extend((depth, side, i) for i in range(length))
                n -= length
            depth += 1
        slots.extend((depth, 5, i) for i in range(n))
        return slots


def optimize(cap: int) -> Solution:
    """Compute the optima through cap in quadratic arithmetic work and space."""
    if cap < 1:
        raise ValueError("At least one leaf is required")
    excess = [0] * (cap + 1)
    links = [None] * (cap + 1)
    lines = {}
    for n in range(3, cap + 1):
        lines[n - 1] = hull(n - 1)
        for s in range(2, n):
            d = n - s
            p = query(lines[s], d)
            score = excess[d] + d * comb(s, 2) + p.at(d)
            if score > excess[n]:
                links[n] = p
                excess[n] = score
    return Solution(excess, links)


class Support:
    """Ordered triplet test in a chain, using its highest occupied link."""

    def __init__(self, sol: Solution, n: int):
        self.slots = sol.positions(n)
        graph, self.groups = probe(1)
        self.probe_support = displayed_triplets(graph)

    def accepts(self, x: int, y: int, z: int) -> bool:
        slots = [self.slots[i] for i in (x, y, z)]
        top = min(depth for depth, _, _ in slots)
        below = [depth > top for depth, _, _ in slots]
        if sum(below) == 2:
            return not below[2]
        marks = []
        for depth, side, pos in slots:
            if depth != top:
                marks.append(self.groups[5][0])
            else:
                rank = sum(d == top and s == side and p < pos for d, s, p in slots)
                marks.append(self.groups[side][rank])
        i, j, k = marks
        return (min(i, j), max(i, j), k) in self.probe_support


class SuffixTable:
    """Counts of supported completions by fixed slots and lower bound on free slots."""

    def __init__(self, supp: Support):
        self.supp = supp
        n = len(supp.slots)
        self.rows = {}
        for triple in permutations(range(n), 3):
            if not supp.accepts(*triple):
                continue
            for mask in range(7):
                key = tuple(
                    p if mask & (1 << i) else None for i, p in enumerate(triple)
                )
                first = min(p for p, v in zip(triple, key) if v is None)
                if key not in self.rows:
                    self.rows[key] = [0] * (n + 1)
                self.rows[key][first] += 1
        for row in self.rows.values():
            for j in range(n - 1, -1, -1):
                row[j] += row[j + 1]

    def count(self, key: tuple, start: int) -> int:
        if None not in key:
            return int(self.supp.accepts(*key))
        return self.rows[key][start] if key in self.rows else 0


def label(sol: Solution, n: int, weighted: list[tuple[int, int, int, int]]) -> dict:
    """Nonnegative integer weights on triples (x,y,z,w) mean w copies of xy|z."""
    if n < 3:
        raise ValueError("Triplets require at least three leaves")
    for x, y, z, w in weighted:
        if any(type(v) is not int for v in (x, y, z, w)) or len({x, y, z}) != 3:
            raise ValueError(
                "Expected integer triples of distinct labels and integer weights"
            )
        if min(x, y, z, w) < 0 or max(x, y, z) >= n:
            raise ValueError("Labels or weights out of range")
    supp = Support(sol, n)
    table = SuffixTable(supp)
    positions = [None] * n
    remaining = set(range(n))
    for k in range(n):
        m = n - k - 1
        scale = perm(m, min(m, 3))
        factors = [scale // perm(m, r) if r <= m else 0 for r in range(4)]

        def score(key, k=k, factors=factors):
            return table.count(key, k + 1) * factors[key.count(None)]

        delta = [0] * n
        for x, y, z, weight in weighted:
            ids = x, y, z
            key = tuple(positions[i] for i in ids)
            baseline = score(key)
            for j, name in enumerate(ids):
                if key[j] is None:
                    fixed = key[:j] + (k,) + key[j + 1 :]
                    delta[name] += weight * (score(fixed) - baseline)
        chosen = max(remaining, key=lambda i: (delta[i], -i))
        positions[chosen] = k
        remaining.remove(chosen)
    earned = sum(
        w
        for x, y, z, w in weighted
        if supp.accepts(positions[x], positions[y], positions[z])
    )
    total = sum(w for _, _, _, w in weighted)
    assert 3 * comb(n, 3) * earned >= sol.count(n) * total
    return {
        "position_by_label": positions,
        "displayed_weight": earned,
        "total_weight": total,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("leaves", type=int)
    parser.add_argument("--network", action="store_true")
    parser.add_argument(
        "--weights", type=Path, help="JSON rows [x,y,z,weight] using zero-based labels"
    )
    args = parser.parse_args()
    n = args.leaves
    sol = optimize(n)
    result = {"optimum_counts": [sol.count(i) for i in range(1, n + 1)]}
    if args.network:
        result["network"] = asdict(build(sol.plan(n)))
    if args.weights:
        result["labeling"] = label(sol, n, json.loads(args.weights.read_text()))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
