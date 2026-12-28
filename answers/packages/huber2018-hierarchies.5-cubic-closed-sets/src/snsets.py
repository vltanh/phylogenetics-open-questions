#!/usr/bin/env python3
"""All generalized SN-sets in cubic time and quadratic auxiliary space.

A dense table has one mask per unordered triple in colexicographic order.
For a < b < c, bits 1, 2, 4, 8 mean ab|c, ac|b, bc|a, a|b|c.
Masks may contain several bits. Taxa are 0,...,n-1. No graph edges are stored.
The SCC/closure characterization is Jansson--Nguyen--Sung (2006), Section 3.1.
The star reduction and implicit-neighbour adapter are documented in the paper.
"""
from __future__ import annotations
from dataclasses import dataclass
from itertools import combinations
from typing import Iterable, Iterator
import argparse
import json


def triple_index(a: int, b: int, c: int) -> int:
    """Colex rank of an increasing triple (constant many word operations)."""
    if not 0 <= a < b < c:
        raise ValueError("triple_index expects 0 <= a < b < c")
    return c * (c - 1) * (c - 2) // 6 + b * (b - 1) // 2 + a


def pair_index(n: int, a: int, b: int) -> int:
    if a == b:
        return a
    if a > b:
        a, b = b, a
    return n + b * (b - 1) // 2 + a


@dataclass(frozen=True)
class DenseTriplets:
    n: int
    masks: tuple[int, ...]

    def __post_init__(self) -> None:
        if not isinstance(self.n, int) or isinstance(self.n, bool) or self.n < 1:
            raise ValueError("n must be a positive integer")
        expected = self.n * (self.n - 1) * (self.n - 2) // 6
        if len(self.masks) != expected:
            raise ValueError(f"expected {expected} masks, got {len(self.masks)}")
        if any(not isinstance(m, int) or isinstance(m, bool) or not 1 <= m <= 15
               for m in self.masks):
            raise ValueError("dense masks must be integers in 1,...,15")

    def cell(self, a: int, b: int, c: int) -> int:
        a, b, c = sorted((a, b, c))
        return self.masks[triple_index(a, b, c)]

    def forces(self, a: int, b: int, c: int) -> bool:
        """Two taxa a,b in a closed set force the third c into that set."""
        if a == b or a == c or b == c:
            return False
        x, y, z = sorted((a, b, c))
        cherry_bit = 1 if c == z else 2 if c == y else 4
        mask = self.masks[triple_index(x, y, z)]
        return bool(mask & (15 ^ cherry_bit))

    def expanded(self) -> "DenseTriplets":
        return DenseTriplets(self.n, tuple(7 if m & 8 else m for m in self.masks))


@dataclass(frozen=True)
class ClosedHierarchy:
    """The complete hierarchy, represented by leaf lists and parent indices."""
    n: int
    clusters: tuple[tuple[int, ...], ...]
    parent: tuple[int | None, ...]
    leaf_node: tuple[int, ...]
    pair_node: tuple[int, ...]
    lca_table: tuple[tuple[int, ...], ...]

    def closure_node(self, seed: Iterable[int]) -> int:
        iterator = iter(seed)
        try:
            first = next(iterator)
        except StopIteration:
            raise ValueError("closure_node requires a nonempty seed") from None
        if not isinstance(first, int) or not 0 <= first < self.n:
            raise ValueError("seed taxon out of range")
        node = self.leaf_node[first]
        for taxon in iterator:
            if not isinstance(taxon, int) or not 0 <= taxon < self.n:
                raise ValueError("seed taxon out of range")
            node = self.lca_table[node][self.leaf_node[taxon]]
        return node

    def closure(self, seed: Iterable[int]) -> tuple[int, ...]:
        return self.clusters[self.closure_node(seed)]

    def as_dict(self) -> dict:
        return {"n": self.n, "clusters": self.clusters, "parent": self.parent}


def _implicit_scc(table: DenseTriplets) -> tuple[list[int], int, list[tuple[int, int]]]:
    """Iterative Kosaraju on the JNS graph, generating both adjacencies."""
    n = table.n
    pairs = [(a, b) for b in range(1, n) for a in range(b)]
    vertices = n + len(pairs)

    def forward(v: int) -> Iterator[int]:
        if v < n:
            return
        a, b = pairs[v - n]
        yield a
        yield b
        for c in range(n):
            if c != a and c != b and table.forces(a, b, c):
                yield pair_index(n, a, c)
                yield pair_index(n, b, c)

    def backward(v: int) -> Iterator[int]:
        if v < n:
            for b in range(n):
                if b != v:
                    yield pair_index(n, v, b)
            return
        a, b = pairs[v - n]
        for c in range(n):
            if c != a and c != b:
                if table.forces(a, c, b):
                    yield pair_index(n, a, c)
                if table.forces(b, c, a):
                    yield pair_index(n, b, c)

    seen = [False] * vertices
    finish: list[int] = []
    for start in range(vertices):
        if seen[start]:
            continue
        seen[start] = True
        stack = [(start, forward(start))]
        while stack:
            v, edges = stack[-1]
            target = next(edges, None)
            if target is None:
                stack.pop()
                finish.append(v)
            elif not seen[target]:
                seen[target] = True
                stack.append((target, forward(target)))

    component = [-1] * vertices
    count = 0
    for start in reversed(finish):
        if component[start] != -1:
            continue
        component[start] = count
        stack = [start]
        while stack:
            v = stack.pop()
            for target in backward(v):
                if component[target] == -1:
                    component[target] = count
                    stack.append(target)
        count += 1
    return component, count, pairs


def build_closed_hierarchy(table: DenseTriplets) -> ClosedHierarchy:
    """Return every nonempty generalized SN-set and all subset-closure queries.

    Time O(n^3), auxiliary memory O(n^2) words, excluding the dense input.
    The implementation uses dense arrays, not hash tables, for graph operations.
    Python integer bit complexity is not claimed to be unit cost.
    """
    n = table.n
    component, count, pairs = _implicit_scc(table)
    if count > 2 * n - 1:
        raise AssertionError("dense pair graph exceeded the JNS component bound")
    # At most 2n-1 SCCs: their Boolean condensation matrix has quadratic size.
    edges = [[False] * count for _ in range(count)]
    for offset, (a, b) in enumerate(pairs):
        source = component[n + offset]
        edges[source][component[a]] = True
        edges[source][component[b]] = True
        for c in range(n):
            if c != a and c != b and table.forces(a, b, c):
                edges[source][component[pair_index(n, a, c)]] = True
                edges[source][component[pair_index(n, b, c)]] = True
    for v in range(count):
        edges[v][v] = False
    adjacency = [[w for w in range(count) if edges[v][w]] for v in range(count)]

    reachable = []
    clusters = []
    for start in range(count):
        reached = [False] * count
        reached[start] = True
        stack = [start]
        while stack:
            v = stack.pop()
            for w in adjacency[v]:
                if not reached[w]:
                    reached[w] = True
                    stack.append(w)
        reachable.append(reached)
        clusters.append(tuple(x for x in range(n) if reached[component[x]]))

    parent: list[int | None] = [None] * count
    for child in range(count):
        best = None
        for candidate in range(count):
            if candidate != child and reachable[candidate][child]:
                if best is None or len(clusters[candidate]) < len(clusters[best]):
                    best = candidate
        parent[child] = best
    roots = [v for v in range(count) if parent[v] is None]
    if len(roots) != 1:
        raise AssertionError("condensation does not define one hierarchy root")
    children: list[list[int]] = [[] for _ in range(count)]
    for v, p in enumerate(parent):
        if p is not None:
            children[p].append(v)
    # Root-before-descendant order suffices for the quadratic LCA dynamic program.
    order = [roots[0]]
    depth = [0] * count
    for v in order:
        for w in children[v]:
            depth[w] = depth[v] + 1
            order.append(w)
    lca = [[-1] * count for _ in range(count)]
    for u in order:
        for v in order:
            if u == v:
                lca[u][v] = u
            elif depth[u] >= depth[v]:
                p = parent[u]
                assert p is not None
                lca[u][v] = lca[p][v]
            else:
                p = parent[v]
                assert p is not None
                lca[u][v] = lca[u][p]
            if lca[u][v] < 0:
                raise AssertionError("LCA schedule failed")
    return ClosedHierarchy(n, tuple(clusters), tuple(parent), tuple(component[:n]),
                           tuple(component), tuple(map(tuple, lca)))


def partition_tree_table(n: int, a_size: int) -> DenseTriplets:
    """The dense table of the tree with two star children A=[0,a_size), B."""
    if not 0 < a_size < n:
        raise ValueError("need two nonempty blocks")
    masks = [0] * (n * (n - 1) * (n - 2) // 6)
    for a, b, c in combinations(range(n), 3):
        block = (a < a_size, b < a_size, c < a_size)
        if block[0] == block[1] == block[2]:
            mask = 8
        elif block[0] == block[1]:
            mask = 1
        elif block[0] == block[2]:
            mask = 2
        else:
            mask = 4
        masks[triple_index(a, b, c)] = mask
    return DenseTriplets(n, tuple(masks))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", help="JSON with n and colex-ordered masks")
    parser.add_argument("--demo", action="store_true")
    args = parser.parse_args()
    if args.demo:
        table = partition_tree_table(8, 4)
    elif args.input:
        with open(args.input, encoding="utf-8") as stream:
            data = json.load(stream)
        table = DenseTriplets(data["n"], tuple(data["masks"]))
    else:
        parser.error("supply an input JSON file or --demo")
    print(json.dumps(build_closed_hierarchy(table).as_dict(), indent=2))


if __name__ == "__main__":
    main()
