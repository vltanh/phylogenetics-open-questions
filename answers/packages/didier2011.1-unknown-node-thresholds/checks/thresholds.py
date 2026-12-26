"""Exact unknown-node-sensitive binary parametric parsimony.

All arithmetic after input parsing uses fractions.Fraction.  An input is a rooted
tree in parent-before-child order, with parent[0] == -1 and observations in
{0, 1, None}.  This module computes every node's two availability thresholds for
the cost (# 0->1 changes) + lambda * (# 1->0 changes), for every lambda > 0.

The main algorithm uses O(N + m^2) arithmetic operations, where m is the number
of unknown nodes.  It retains unary nodes and all zero intervals of messages.
Its output is marginal state availability, not independent joint choices.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Optional
import argparse
import json


@dataclass(frozen=True)
class PWL:
    """Continuous affine pieces on [-1,1], with sorted interior breakpoints."""

    breaks: tuple[Q, ...]
    pieces: tuple[tuple[Q, Q], ...]  # intercept, slope

    def __post_init__(self):
        assert len(self.pieces) == len(self.breaks) + 1
        assert all(x < y for x, y in zip(self.breaks, self.breaks[1:]))
        assert all(-1 < z < 1 for z in self.breaks)
        for i, z in enumerate(self.breaks):
            a, b = self.pieces[i]
            c, d = self.pieces[i + 1]
            assert a + b * z == c + d * z

    @staticmethod
    def affine(a=0, b=0):
        return PWL((), ((Q(a), Q(b)),))

    @property
    def monotone(self):
        return all(b >= 0 for a, b in self.pieces)

    def value(self, x):
        x = Q(x)
        assert -1 <= x <= 1
        i = 0
        while i < len(self.breaks) and self.breaks[i] <= x:
            i += 1
        a, b = self.pieces[i]
        return a + b * x

    def add(self, other: "PWL", scale=1, counter=None):
        """A linear merge; does not sort a fresh union of breakpoints."""
        i = j = 0
        breaks, pieces = [], []
        while True:
            if counter is not None:
                counter[0] += 1
            a, b = self.pieces[i]
            c, d = other.pieces[j]
            piece = (a + scale * c, b + scale * d)
            if not pieces or pieces[-1] != piece:
                pieces.append(piece)
                if i or j:
                    breaks.append(left)
            if i == len(self.breaks) and j == len(other.breaks):
                break
            x = self.breaks[i] if i < len(self.breaks) else Q(1)
            y = other.breaks[j] if j < len(other.breaks) else Q(1)
            left = min(x, y)
            if x == left:
                i += 1
            if y == left:
                j += 1
        return PWL(tuple(breaks), tuple(pieces))

    def clipped(self, counter=None):
        """Clamp a monotone PWL to [-1,1] in one scan."""
        assert self.monotone
        breaks, pieces = [], []

        def emit(left, piece):
            if not pieces or pieces[-1] != piece:
                if pieces:
                    breaks.append(left)
                pieces.append(piece)

        bounds = (Q(-1),) + self.breaks + (Q(1),)
        for i, (a, b) in enumerate(self.pieces):
            if counter is not None:
                counter[0] += 1
            lo, hi = bounds[i], bounds[i + 1]
            cuts = [lo]
            if b:
                for level in (-1, 1):
                    z = (level - a) / b
                    if lo < z < hi:
                        cuts.append(z)
            cuts.append(hi)
            for left, right in zip(cuts, cuts[1:]):
                mid = (left + right) / 2
                val = a + b * mid
                piece = (Q(-1), Q(0)) if val <= -1 else (
                    (Q(1), Q(0)) if val >= 1 else (a, b)
                )
                emit(left, piece)
        result = PWL(tuple(breaks), tuple(pieces))
        assert len(result.breaks) <= len(self.breaks) + 2
        return result

    def thresholds(self, counter=None):
        """(first theta allowing 0, last theta allowing 1); endpoints are sentinels."""
        assert self.monotone
        if self.value(-1) > 0:
            return Q(-1), Q(-1)
        if self.value(1) < 0:
            return Q(1), Q(1)
        bounds = (Q(-1),) + self.breaks + (Q(1),)
        zeros = []
        for i, (a, b) in enumerate(self.pieces):
            if counter is not None:
                counter[0] += 1
            lo, hi = bounds[i], bounds[i + 1]
            if b:
                z = -a / b
                if lo <= z <= hi:
                    zeros.extend((z, z))
            elif a == 0:
                zeros.extend((lo, hi))
        if zeros:
            return min(zeros), max(zeros)
        # A nonzero affine sign has an empty level set on the closed domain.
        return (Q(-1), Q(-1)) if self.value(0) > 0 else (Q(1), Q(1))


@dataclass
class Kernel:
    parent: list[int]
    observations: list[Optional[int]]
    active: list[bool]
    unknown: list[int]
    index: dict[int, int]
    adjacency: list[list[int]]
    a: list[int]
    b: list[int]
    constant: tuple[int, int]


def compress(parent, observations):
    parent, observations = list(parent), list(observations)
    n = len(parent)
    if n == 0 or len(observations) != n or parent[0] != -1:
        raise ValueError("nonempty rooted tree and one observation per node required")
    if any(not 0 <= parent[v] < v for v in range(1, n)):
        raise ValueError("parents must precede children")
    if any(x not in (None, 0, 1) for x in observations):
        raise ValueError("observations must be 0, 1, or null")
    active = [x is not None for x in observations]
    for v in range(n - 1, 0, -1):
        if active[v]:
            active[parent[v]] = True
    unknown = [v for v in range(n) if active[v] and observations[v] is None]
    index = {v: i for i, v in enumerate(unknown)}
    k = len(unknown)
    adjacency = [[] for _ in range(k)]
    a, b = [0] * k, [0] * k
    c0 = c1 = 0
    for v in range(1, n):
        if not active[v]:
            continue
        u = parent[v]
        xu, xv = observations[u], observations[v]
        iu, iv = index.get(u), index.get(v)
        if iu is not None:
            b[iu] += 1
        else:
            c1 += xu
        if iv is not None:
            b[iv] -= 1
        else:
            c1 -= xv
        if iu is not None and iv is not None:
            adjacency[iu].append(iv)
            adjacency[iv].append(iu)
        elif iu is not None:
            c0 += xv
            a[iu] += 1 - 2 * xv
        elif iv is not None:
            c0 += xu
            a[iv] += 1 - 2 * xu
        else:
            c0 += int(xu != xv)
    assert all(x >= 0 for x in b)
    return Kernel(parent, observations, active, unknown, index, adjacency, a, b, (c0, c1))


def solve(parent, observations, keep_messages=False):
    """Return exact all-node thresholds and diagnostic arithmetic-work counts."""
    kernel = compress(parent, observations)
    n, k = len(kernel.parent), len(kernel.unknown)
    counter = [0]
    ans = [None] * n
    for v, state in enumerate(kernel.observations):
        if state is not None:
            ans[v] = (Q(-1), Q(-1)) if state == 0 else (Q(1), Q(1))
    if not kernel.active[0]:
        ans = [(Q(-1), Q(1))] * n
        return {"theta": ans, "lambda": [(Q(0), None)] * n,
                "unknown_core": 0, "scan_steps": 0, "messages": {}}
    # Root each component of the unknown forest, independent of the phylogenetic root.
    order, forest_parent = [], [-2] * k
    for root in range(k):
        if forest_parent[root] != -2:
            continue
        forest_parent[root] = -1
        stack = [root]
        while stack:
            v = stack.pop()
            order.append(v)
            for w in kernel.adjacency[v]:
                if w == forest_parent[v]:
                    continue
                forest_parent[w] = v
                stack.append(w)
    raw, upward, incoming = {}, {}, {}
    size = [1] * k
    messages = {}
    for v in reversed(order):
        f = PWL.affine(kernel.a[v], kernel.b[v])
        for w in kernel.adjacency[v]:
            if forest_parent[w] == v:
                f = f.add(upward[w], counter=counter)
                size[v] += size[w]
        assert f.monotone
        raw[v] = f
        if forest_parent[v] != -1:
            upward[v] = f.clipped(counter=counter)
            assert len(upward[v].breaks) <= 2 * size[v]
            messages[v, forest_parent[v]] = upward[v]
    for v in order:
        f = raw[v]
        if forest_parent[v] != -1:
            f = f.add(incoming[v], counter=counter)
        assert f.monotone
        assert len(f.breaks) <= 2 * max(k - 1, 0)
        ans[kernel.unknown[v]] = f.thresholds(counter)
        for w in kernel.adjacency[v]:
            if forest_parent[w] == v:
                incoming[w] = f.add(upward[w], scale=-1, counter=counter).clipped(counter)
                messages[v, w] = incoming[w]
    # Every removed pendant unknown subtree copies its attachment at positive lambda.
    for v in range(n):
        if ans[v] is None:
            assert not kernel.active[v] and v != 0
            ans[v] = ans[kernel.parent[v]]

    def to_lambda(t):
        return None if t == 1 else (1 + t) / (1 - t)

    return {"theta": ans, "lambda": [tuple(map(to_lambda, pair)) for pair in ans],
            "unknown_core": k, "scan_steps": counter[0],
            "messages": messages if keep_messages else {}}


def states_at(theta_thresholds, lam):
    lam = Q(lam)
    if lam <= 0:
        raise ValueError("lambda must be strictly positive")
    t = (lam - 1) / (lam + 1)
    return [{s for s, allowed in ((0, t >= lo), (1, t <= hi)) if allowed}
            for lo, hi in theta_thresholds]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON file with parent and observations arrays")
    args = parser.parse_args()
    with open(args.input) as handle:
        data = json.load(handle)
    result = solve(data["parent"], data["observations"])
    result.pop("messages")
    print(json.dumps(result, default=lambda x: str(x), indent=2))


if __name__ == "__main__":
    main()
