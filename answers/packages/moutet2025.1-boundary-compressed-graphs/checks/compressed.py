#!/usr/bin/env python3
"""Exact marginal graphs for unit-cost deletion-only parsimony.

The input is a rooted binary tree (nested pairs, with integer leaf labels) and
maximal sorted inclusive gap intervals in coordinates 1,...,m.  No column may
be absent at every leaf.  The implementation never expands a long input block.
The gap/graph rules are Moutet--Rivals--Pardi (2025), Rules R1 and R3; this
implementation runs them on the boundary-compressed alignment.
"""
from dataclasses import dataclass
from fractions import Fraction
from typing import Union

Tree = Union[int, tuple["Tree", "Tree"]]
Gap = tuple[int, int]
LabelledGap = tuple[int, int, str]


def merge_unique(a: list[int], b: list[int]) -> list[int]:
    """Linear merge; both inputs are already increasing, without repetitions."""
    i = j = 0
    out = []
    while i < len(a) or j < len(b):
        if j == len(b) or (i < len(a) and a[i] < b[j]):
            x = a[i]
            i += 1
        elif i == len(a) or b[j] < a[i]:
            x = b[j]
            j += 1
        else:
            x = a[i]
            i += 1
            j += 1
        out.append(x)
    return out


def binary_gaps(row: tuple[bool, ...]) -> list[Gap]:
    """Raw-matrix adapter.  This adapter, unlike the compressed solver, is O(m)."""
    result = []
    first = None
    for k, present in enumerate(row + (True,), start=1):
        if not present and first is None:
            first = k
        elif present and first is not None:
            result.append((first, k - 1))
            first = None
    return result


@dataclass(frozen=True)
class Blocks:
    # Half-open raw intervals [cuts[i], cuts[i+1]) form compressed sites i+1.
    cuts: tuple[int, ...]

    @property
    def q(self) -> int:
        return len(self.cuts) - 1

    @property
    def widths(self) -> tuple[int, ...]:
        return tuple(b - a for a, b in zip(self.cuts, self.cuts[1:]))

    def expand_gaps(self, gaps: list[Gap]) -> list[Gap]:
        return [(self.cuts[i - 1], self.cuts[j] - 1) for i, j in gaps]

    def expand_row(self, row: tuple[bool, ...]) -> tuple[bool, ...]:
        """Explicit optional output; its running time necessarily depends on m."""
        if len(row) != self.q:
            raise ValueError("wrong compressed row length")
        return tuple(x for x, width in zip(row, self.widths) for _ in range(width))


def compress(m: int, gap_rows: list[list[Gap]]) -> tuple[Blocks, list[list[Gap]]]:
    if m < 0 or not gap_rows:
        raise ValueError("nonnegative length and at least one leaf are required")
    cuts = [1] if m == 0 else [1, m + 1]
    for row in gap_rows:
        last = -1
        endpoints = []
        for i, j in row:
            if not (1 <= i <= j <= m) or i <= last + 1:
                raise ValueError("gaps must be sorted, maximal, nonoverlapping intervals")
            endpoints.extend((i, j + 1))
            last = j
        cuts = merge_unique(cuts, endpoints)
    blocks = Blocks(tuple(cuts))
    # Each row is scanned once against the common list: O(n(q+1)), no sort,
    # hash-table assumption, or binary search is hidden in the bound.
    compressed = []
    present_somewhere = [False] * blocks.q
    for row in gap_rows:
        j = 0
        bits = []
        for k, first in enumerate(cuts[:-1]):
            while j < len(row) and row[j][1] < first:
                j += 1
            present = j == len(row) or first < row[j][0]
            bits.append(present)
            present_somewhere[k] |= present
        compressed.append(binary_gaps(tuple(bits)))
    if not all(present_somewhere):
        raise ValueError("all-gap columns are outside the DPP input model")
    return blocks, compressed


def intersect_labels(a: list[LabelledGap], b: list[LabelledGap]) -> list[LabelledGap]:
    """Original R1, implemented as a two-pointer interval intersection."""
    i = j = 0
    result = []
    while i < len(a) and j < len(b):
        x, y = a[i], b[j]
        lo, hi = max(x[0], y[0]), min(x[1], y[1])
        if lo <= hi:
            if x[:2] == y[:2]:
                count = (x[2] != "P") + (y[2] != "P")
                kind = ("P", "C", "0")[count]
            elif x[0] >= y[0] and x[1] <= y[1]:
                kind = "C" if x[2] != "P" else "P"
            elif y[0] >= x[0] and y[1] <= x[1]:
                kind = "C" if y[2] != "P" else "P"
            else:
                kind = "P"
            result.append((lo, hi, kind))
        if x[1] <= y[1]:
            i += 1
        if y[1] <= x[1]:
            j += 1
    return result


def graph_step(q: int, gaps: list[LabelledGap], parent: list[list[int]]) -> list[list[int]]:
    """R3 in O(q+|E_parent|), with deterministic duplicate suppression."""
    cover = [False] * (q + 2)
    copy_limit = [-1] * (q + 2)
    new_skip = [-1] * (q + 2)
    out = [[] for _ in range(q + 2)]
    for lo, hi, kind in gaps:
        for x in range(lo, hi + 1):
            cover[x] = True
        if kind in ("0", "C"):
            new_skip[lo - 1] = hi + 1
            out[lo - 1].append(hi + 1)
        if kind in ("P", "C"):
            # Expanded gap intervals meet only at endpoints. A forward arc
            # beginning at a shared endpoint belongs to the interval on its right.
            for x in range(lo - 1, hi + 1):
                copy_limit[x] = hi + 1
    for x in range(q + 1):
        if not cover[x] and not cover[x + 1]:
            out[x].append(x + 1)
    for x, targets in enumerate(parent):
        for y in targets:
            if y <= copy_limit[x] and y != new_skip[x]:
                out[x].append(y)
    return out


@dataclass
class Reconstruction:
    blocks: Blocks
    children: list[tuple[int, int] | None]
    leaf_ids: list[int | None]
    root: int
    labels: list[list[LabelledGap]]
    graphs: list[list[list[int]]]

    def path_summary(self, v: int) -> dict:
        """Counts DISTINCT node rows, not whole-tree extensions or a posterior.

        This is standard DAG path dynamic programming. Counts take O(q) bits;
        O(q) arithmetic operations need not mean O(q) bit operations.
        """
        adj = self.graphs[v]
        q = self.blocks.q
        suffix = [0] * (q + 2)
        low = [None] * (q + 2)
        high = [None] * (q + 2)
        suffix[-1], low[-1], high[-1] = 1, 0, 0
        widths = (0,) + self.blocks.widths + (0,)
        for x in range(q, -1, -1):
            suffix[x] = sum(suffix[y] for y in adj[x])
            usable = [y for y in adj[x] if suffix[y]]
            if usable:
                low[x] = min(widths[y] + low[y] for y in usable)
                high[x] = max(widths[y] + high[y] for y in usable)
        prefix = [0] * (q + 2)
        prefix[0] = 1
        for x in range(q + 1):
            for y in adj[x]:
                prefix[y] += prefix[x]
        assert suffix[0] > 0
        occupancy = [Fraction(prefix[x] * suffix[x], suffix[0]) for x in range(1, q + 1)]
        return dict(number_of_rows=suffix[0], min_length=low[0], max_length=high[0],
                    uniform_row_presence=occupancy, suffix=suffix)

    def sample_row_gaps(self, v: int, rng) -> list[Gap]:
        """Uniform DISTINCT node-row sampler; rng.randrange must be unbiased."""
        suffix = self.path_summary(v)["suffix"]
        return self.unrank_row_gaps(v, rng.randrange(suffix[0]), suffix)

    def unrank_row_gaps(self, v: int, rank: int, suffix=None) -> list[Gap]:
        """Bijection from [0, number_of_rows) to distinct node rows in gap form."""
        if suffix is None:
            suffix = self.path_summary(v)["suffix"]
        if not 0 <= rank < suffix[0]:
            raise ValueError("row rank is out of range")
        x, gap_row = 0, []
        while x != self.blocks.q + 1:
            for y in self.graphs[v][x]:
                if rank < suffix[y]:
                    if y > x + 1:
                        gap_row.append((x + 1, y - 1))
                    x = y
                    break
                rank -= suffix[y]
        return self.blocks.expand_gaps(gap_row)


def solve(tree: Tree, m: int, gap_rows: list[list[Gap]]) -> Reconstruction:
    """O(n(b+1)) word-RAM time/space from sorted gap-form input."""
    blocks, encoded = compress(m, gap_rows)
    children, leaves, labels = [], [], []
    used, leaf_count = [False] * len(gap_rows), 0
    stack, completed = [(tree, False)], []
    while stack:
        t, ready = stack.pop()
        if isinstance(t, int):
            if t not in range(len(gap_rows)) or used[t]:
                raise ValueError("each leaf label must occur exactly once")
            used[t] = True
            leaf_count += 1
            ch, leaf, lab = None, t, [(i, j, "0") for i, j in encoded[t]]
        elif not ready:
            if not isinstance(t, tuple) or len(t) != 2:
                raise ValueError("the tree must be rooted and binary")
            stack.extend(((t, True), (t[1], False), (t[0], False)))
            continue
        else:
            b, a = completed.pop(), completed.pop()
            ch, leaf, lab = (a, b), None, intersect_labels(labels[a], labels[b])
        v = len(children)
        children.append(ch)
        leaves.append(leaf)
        labels.append(lab)
        completed.append(v)
    root = completed[0]
    if leaf_count != len(gap_rows):
        raise ValueError("tree and alignment leaf sets differ")
    graphs = [None] * len(children)
    q = blocks.q
    graphs[root] = [[x + 1] if x <= q else [] for x in range(q + 2)]
    if labels[root]:
        raise AssertionError("root gap contradicts a nonempty input column")
    for v in range(root, -1, -1):
        if children[v] is not None:
            for c in children[v]:
                graphs[c] = graph_step(q, labels[c], graphs[v])
    return Reconstruction(blocks, children, leaves, root, labels, graphs)


if __name__ == "__main__":
    # The four-leaf worked example in Moutet et al.; x has 4 rows, y has 9.
    r = solve((0, (1, (2, 3))), 11,
              [[], [(2, 2), (6, 6), (9, 10)], [(2, 3), (5, 7), (10, 11)],
               [(1, 3), (5, 8), (10, 11)]])
    for v, ch in enumerate(r.children):
        if ch is not None:
            print(v, r.path_summary(v))
