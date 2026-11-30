#!/usr/bin/env python3
"""Exact cherry decoder for path-covering quartet systems.

Positive record weights may be ignored: only zero versus positive support is used.
This module does not call QMC. On failure a caller may use any usual QMC routine
on the original records. The returned tree is independently checked against them.
"""
from __future__ import annotations
import argparse
from collections import deque
from dataclasses import dataclass
import json
from typing import Iterable

Quartet = tuple[int, int, int, int]
Component = int | tuple["Component", "Component"]


def cross_pairs(q: Quartet):
    a, b, c, d = q
    return ((a, c), (a, d), (b, c), (b, d))


@dataclass
class Decoded:
    components: tuple[Component, ...] | None
    merges: list[tuple[int, int]]
    record_moves: int
    discarded: int
    certified: bool
    reason: str

    def newick(self) -> str | None:
        if self.components is None:
            return None
        # Iterative serialization also handles caterpillars deeper than Python's
        # recursion limit; the three components form the final unrooted vertex.
        tokens = []
        stack = [self.components]
        while stack:
            item = stack.pop()
            if isinstance(item, str):
                tokens.append(item)
            elif isinstance(item, int):
                tokens.append(str(item))
            else:
                tokens.append('(')
                stack.append(')')
                for i in range(len(item) - 1, -1, -1):
                    stack.append(item[i])
                    if i:
                        stack.append(',')
        return ''.join(tokens) + ';'


class TreeQueries:
    """Literal tree, binary-lifting LCA, and distance quartet queries."""
    def __init__(self, components: tuple[Component, ...], n: int):
        self.adj = {i: [] for i in range(n)}
        root = n
        next_vertex = n + 1
        self.adj[root] = []
        pending = [(c, root) for c in components]
        while pending:
            component, parent_vertex = pending.pop()
            if isinstance(component, int):
                v = component
            else:
                v = next_vertex
                next_vertex += 1
                self.adj[v] = []
                pending.extend((child, v) for child in component)
            self.adj[parent_vertex].append(v)
            self.adj[v].append(parent_vertex)
        count = next_vertex
        self.depth = [0] * count
        parent = [root] * count
        stack = [root]
        for v in stack:
            for u in self.adj[v]:
                if u == parent[v]:
                    continue
                parent[u] = v
                self.depth[u] = self.depth[v] + 1
                stack.append(u)
        self.up = [parent]
        for _ in range(max(1, count.bit_length())):
            self.up.append([self.up[-1][self.up[-1][v]] for v in range(count)])

    def lca(self, a: int, b: int) -> int:
        if self.depth[a] < self.depth[b]:
            a, b = b, a
        diff = self.depth[a] - self.depth[b]
        for k in range(len(self.up)):
            if diff >> k & 1:
                a = self.up[k][a]
        if a == b:
            return a
        for k in range(len(self.up) - 1, -1, -1):
            if self.up[k][a] != self.up[k][b]:
                a, b = self.up[k][a], self.up[k][b]
        return self.up[0][a]

    def distance(self, a: int, b: int) -> int:
        return self.depth[a] + self.depth[b] - 2 * self.depth[self.lca(a, b)]

    def displays(self, q: Quartet) -> bool:
        a, b, c, d = q
        within = self.distance(a, b) + self.distance(c, d)
        cross1 = self.distance(a, c) + self.distance(b, d)
        cross2 = self.distance(a, d) + self.distance(b, c)
        return within < cross1 == cross2


def decode(n: int, quartets: Iterable[Quartet], *, reverse_queue: bool = False) -> Decoded:
    """Return a checked exact tree, or an explicit request to fall back.

    Taxa are 0..n-1. Input records may repeat. Each record denotes ab|cd.
    Complexity: O(n^2 + m log n) expected unit arithmetic/hash operations
    and O(n^2+m) words. Queue order has no effect on correctness for
    path-covering inputs. The paper gives deterministic direct-address bounds.
    """
    if n < 3:
        raise ValueError('at least three taxa are required')
    original = [tuple(q) for q in quartets]
    for q in original:
        if len(q) != 4 or len(set(q)) != 4 or any(not isinstance(x, int) or not 0 <= x < n for x in q):
            raise ValueError('each quartet needs four distinct integer labels in 0..n-1')
    records = original.copy()
    incidence = [set() for _ in range(n)]
    good = [[0] * n for _ in range(n)]
    queued = [[False] * n for _ in range(n)]
    active = [True] * n
    size = [1] * n
    components: list[Component] = list(range(n))
    candidates = deque()
    moves = discarded = 0
    merges = []

    def queue(a, b):
        if a > b:
            a, b = b, a
        if a != b and active[a] and active[b] and not queued[a][b]:
            queued[a][b] = True
            candidates.append((a, b))

    def adjust(q, delta):
        for a, b in cross_pairs(q):
            if a > b:
                a, b = b, a
            good[a][b] += delta
            assert good[a][b] >= 0
            if delta < 0 and good[a][b] == 0:
                queue(a, b)

    for i, q in enumerate(records):
        for x in q:
            incidence[x].add(i)
        adjust(q, 1)
    for a in range(n):
        for b in range(a + 1, n):
            if good[a][b] == 0:
                queue(a, b)
    remaining = n
    while remaining > 3:
        pair = None
        while candidates:
            a, b = candidates.pop() if reverse_queue else candidates.popleft()
            queued[a][b] = False
            if active[a] and active[b] and good[a][b] == 0:
                pair = a, b
                break
        if pair is None:
            return Decoded(None, merges, moves, discarded, False, 'no zero-good pair; use fallback on original records')
        a, b = pair
        keep, drop = (a, b) if size[a] >= size[b] else (b, a)
        # Count original leaves, not current incidences: this is the doubling invariant.
        assert size[keep] >= size[drop]
        components[keep] = (components[keep], components[drop])
        size[keep] += size[drop]
        merges.append((keep, drop))
        # Process only records that genuinely move. Every surviving record has
        # distinct current labels, so there is at most one drop occurrence.
        for i in tuple(incidence[drop]):
            q = records[i]
            assert q is not None
            adjust(q, -1)
            for x in q:
                incidence[x].remove(i)
            image = tuple(keep if x == drop else x for x in q)
            moves += 1
            if len(set(image)) < 4:
                records[i] = None
                discarded += 1
            else:
                records[i] = image
                for x in image:
                    incidence[x].add(i)
                adjust(image, 1)
        active[drop] = False
        remaining -= 1
    answer = tuple(components[i] for i in range(n) if active[i])
    checker = TreeQueries(answer, n)
    ok = all(checker.displays(q) for q in original)
    return Decoded(answer if ok else None, merges, moves, discarded, ok,
                   'all original quartets displayed' if ok else 'candidate fails original-quartet validation; use fallback')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON containing n and quartets (four integer labels per record)')
    args = parser.parse_args()
    with open(args.input) as f:
        data = json.load(f)
    result = decode(data['n'], data['quartets'])
    print(json.dumps({'certified': result.certified, 'tree': result.newick(),
                      'reason': result.reason, 'record_moves': result.record_moves,
                      'discarded': result.discarded, 'merges': result.merges}, indent=2))


if __name__ == '__main__':
    main()
