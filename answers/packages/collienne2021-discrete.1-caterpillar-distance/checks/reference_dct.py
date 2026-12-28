#!/usr/bin/env python3
"""Reference copied from collienne2021-discrete.2-compressed-distances.

Copyright The-Anh Vu-Le and OpenAI ChatGPT, Apache-2.0.
Exact compressed FindPath+ for raw discrete coalescent trees.

Leaves are the integers 0,...,n-1. An input tree is a nested tuple
    (positive_integer_time, left_child, right_child)
or a leaf integer. Internal times must be distinct and increase to the root.
No external packages are needed. Run this file for a large-height example.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Union

Tree = Union[int, tuple[int, "Tree", "Tree"]]


@dataclass(frozen=True)
class Move:
    """One compact move: node IDs refer to the source tree's fixed vertices.

    length(v,new_time) expands to abs(old_time-new_time) unit length moves.
    rank(u,v) exchanges consecutive times of unrelated internal vertices.
    nni(u,v,z,w) exchanges z, a child of v, with w, the other child of u.
    """
    kind: str
    args: tuple[int, ...]


class MutableTree:
    def __init__(self, tree: Tree):
        leaves: list[int] = []
        pending = [tree]
        while pending:
            t = pending.pop()
            if isinstance(t, int):
                leaves.append(t)
            else:
                if not isinstance(t, tuple) or len(t) != 3:
                    raise ValueError("A branch must be a (time,left,right) tuple")
                pending.extend((t[1], t[2]))
        self.n = len(leaves)
        if self.n < 2 or sorted(leaves) != list(range(self.n)):
            raise ValueError("Use each leaf label 0,...,n-1 exactly once; n>=2")
        self.children: list[list[int]] = [[] for _ in leaves]
        self.parent = [-1] * self.n
        self.time = [0] * self.n
        built = {}
        pending = [(tree, False)]
        while pending:
            t, done = pending.pop()
            if isinstance(t, int):
                continue
            if not done:
                pending.extend(((t, True), (t[2], False), (t[1], False)))
                continue
            a = t[1] if isinstance(t[1], int) else built[id(t[1])]
            b = t[2] if isinstance(t[2], int) else built[id(t[2])]
            v = len(self.time)
            h = t[0]
            if not isinstance(h, int) or isinstance(h, bool) or h <= max(self.time[a], self.time[b]):
                raise ValueError("Internal times must be positive integers increasing to the root")
            self.time.append(h); self.children.append([a, b]); self.parent.append(-1)
            self.parent[a] = v; self.parent[b] = v
            built[id(t)] = v
        self.root = built[id(tree)]
        self.order = sorted(range(self.n, 2 * self.n - 1), key=self.time.__getitem__)
        if len({self.time[v] for v in self.order}) != self.n - 1:
            raise ValueError("Internal times must be pairwise distinct")
        self.pos = [0] * (2 * self.n - 1)
        for i, v in enumerate(self.order):
            self.pos[v] = i

    def key(self) -> tuple[tuple[int, int], ...]:
        """Canonical (leaf bitset,time) collection, used only by checkers."""
        masks = [1 << v for v in range(self.n)] + [0] * (self.n - 1)
        for v in self.order:
            a, b = self.children[v]
            masks[v] = masks[a] | masks[b]
        return tuple(sorted((masks[v], self.time[v]) for v in self.order))

    def nested(self) -> Tree:
        out = list(range(self.n)) + [None] * (self.n - 1)
        for v in self.order:
            a, b = self.children[v]
            out[v] = self.time[v], out[a], out[b]
        return out[self.root]

    def apply(self, move: Move, check: bool = False) -> int:
        if move.kind == "length":
            v, new = move.args
            old = self.time[v]
            if check:
                lo, hi = sorted((old, new))
                assert new > 0
                assert not any(lo <= self.time[w] <= hi for w in self.order if w != v)
                assert all(self.time[c] < new for c in self.children[v])
                assert self.parent[v] == -1 or new < self.time[self.parent[v]]
            self.time[v] = new
            return abs(new - old)
        if move.kind == "rank":
            u, v = move.args
            if check:
                assert abs(self.time[u] - self.time[v]) == 1
                assert self.parent[u] != v and self.parent[v] != u
            self.time[u], self.time[v] = self.time[v], self.time[u]
            i, j = self.pos[u], self.pos[v]
            self.order[i], self.order[j] = self.order[j], self.order[i]
            self.pos[u], self.pos[v] = j, i
            return 1
        if move.kind == "nni":
            u, v, z, w = move.args
            if check:
                assert self.parent[v] == u and self.time[u] == self.time[v] + 1
                assert z in self.children[v] and w in self.children[u] and w != v
            self.children[v][self.children[v].index(z)] = w
            self.children[u][self.children[u].index(w)] = z
            self.parent[z] = u; self.parent[w] = v
            return 1
        raise ValueError("Unknown move kind")


def distance(source: Tree, target: Tree, *, witness: bool = False,
             check: bool = False):
    """Return exact DCT distance; optionally also return an O(n^2)-size witness.

    O(n^2) arithmetic/word operations, O(n) working words excluding the witness.
    All stored integers use O(log(m+1)+log(n+1)) bits. Input validation is included.
    """
    cur, dest = MutableTree(source), MutableTree(target)
    if cur.n != dest.n:
        raise ValueError("Trees must use the same leaf labels")
    n = cur.n
    blocks: list[Move] = []
    cost = 0
    reps = list(range(n)) + [0] * (n - 1)
    for v in dest.order:
        reps[v] = reps[dest.children[v][0]]

    def perform(move: Move):
        nonlocal cost
        cost += cur.apply(move, check=check)
        if witness:
            blocks.append(move)

    for i, dest_v in enumerate(dest.order):
        r = dest.time[dest_v]
        # Empty all target-unoccupied times before r in one stable push.
        # Process high ranks first, so every individual length block is legal.
        for j in range(n - 2, i - 1, -1):
            v = cur.order[j]
            new_time = max(cur.time[v], r + j - i)
            if new_time != cur.time[v]:
                perform(Move("length", (v, new_time)))

        # The two target child clades are already present. One leaf per child
        # is therefore enough to identify the MRCA and every unique NNI.
        a, b = (reps[c] for c in dest.children[dest_v])
        color = [0] * (2 * n - 1)
        color[a], color[b] = 1, 2
        u = -1
        for v in cur.order:
            x, y = cur.children[v]
            color[v] = color[x] | color[y]
            if color[v] == 3 and u == -1:
                u = v
        assert u != -1
        phase_height = cur.time[u]
        phase_start_cost = cost
        while cur.pos[u] > i:
            j = cur.pos[u]
            v = cur.order[j - 1]
            # Skip a whole empty interval before crossing the occupied rank.
            new_time = cur.time[v] + 1
            if cur.time[u] != new_time:
                perform(Move("length", (u, new_time)))
            if cur.parent[v] != u:
                perform(Move("rank", (u, v)))
            else:
                x, y = cur.children[v]
                assert (color[x] == 0) != (color[y] == 0)
                z = x if color[x] == 0 else y
                w = next(c for c in cur.children[u] if c != v)
                perform(Move("nni", (u, v, z, w)))
                color[v] = color[cur.children[v][0]] | color[cur.children[v][1]]
                color[u] = color[cur.children[u][0]] | color[cur.children[u][1]]
                u = v
        if cur.time[u] != r:
            perform(Move("length", (u, r)))
        assert cost - phase_start_cost == phase_height - r
        if check:
            wanted = dict(dest.key())
            actual = dict(cur.key())
            assert all(actual.get(c) == t for c, t in wanted.items() if t <= r)
    if check:
        assert cur.key() == dest.key()
    return (cost, blocks) if witness else cost


def replay(source: Tree, moves: list[Move], *, expanded: bool = False):
    """Independently replay and validate the compact witness.

    expanded=True explicitly emits every unit move; only use for small heights.
    """
    t = MutableTree(source)
    states = [t.key()] if expanded else None
    total = 0
    for move in moves:
        if expanded and move.kind == "length":
            v, h = move.args
            while t.time[v] != h:
                step = 1 if h > t.time[v] else -1
                total += t.apply(Move("length", (v, t.time[v] + step)), check=True)
                states.append(t.key())
        else:
            total += t.apply(move, check=True)
            if expanded:
                states.append(t.key())
    return total, t.nested(), states


if __name__ == "__main__":
    x = (10**100, (1, 0, 1), 2)
    y = (10**100 + 7, 0, (10**99, 1, 2))
    d, certificate = distance(x, y, witness=True, check=True)
    total, result, _ = replay(x, certificate)
    assert total == d and MutableTree(result).key() == MutableTree(y).key()
    print({"distance": d, "compact_blocks": len(certificate), "height_digits": 101})
