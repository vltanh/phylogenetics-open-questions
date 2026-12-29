"""Compute a minimum shared cluster and a longest contraction schedule.

Each rooted tree is a nested list of children with string labels at its leaves.
Supply a list under "trees" or a pair under "left" and "right". Optional weights
apply to the initial minimum. Schedule steps minimize current leaf count.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from pathlib import Path


class RangeMinimum:
    """Euler depths with unit changes, microblock tables and a sparse table."""

    def __init__(self, depth):
        self.depth = depth
        self.size = b = max(1, (len(depth).bit_length() - 1) // 2)
        tables = [None] * (1 << (b - 1))
        self.local = []
        minima = []
        for start in range(0, len(depth), b):
            end = min(start + b, len(depth))
            signature = 0
            for i in range(start + 1, end):
                signature = (signature << 1) | int(depth[i] > depth[i - 1])
            signature <<= b - (end - start)
            if tables[signature] is None:
                offsets = [0]
                for i in range(b - 2, -1, -1):
                    offsets.append(offsets[-1] + (1 if (signature >> i) & 1 else -1))
                local = [[0] * b for _ in range(b)]
                for i in range(b):
                    winner = i
                    for j in range(i, b):
                        if offsets[j] < offsets[winner]:
                            winner = j
                        local[i][j] = winner
                tables[signature] = local
            self.local.append(tables[signature])
            minima.append(start + self.local[-1][0][end - start - 1])
        self.rows = [minima]
        width = 1
        while 2 * width <= len(minima):
            last = self.rows[-1]
            self.rows.append(
                [
                    self.better(last[i], last[i + width])
                    for i in range(len(minima) - 2 * width + 1)
                ]
            )
            width *= 2

    def better(self, a, b):
        return a if self.depth[a] <= self.depth[b] else b

    def query(self, a, b):
        length = self.size
        i, left = divmod(a, length)
        j, right = divmod(b, length)
        if i == j:
            return i * length + self.local[i][left][right]
        first = i * length + self.local[i][left][length - 1]
        last = j * length + self.local[j][0][right]
        best = self.better(first, last)
        if j > i + 1:
            level = (j - i - 1).bit_length() - 1
            row = self.rows[level]
            best = self.better(best, self.better(row[i + 1], row[j - (1 << level)]))
        return best


class TreeIndex:
    """Local vertex numbers follow preorder. Graph numbers include the offset."""

    def __init__(self, root, offset, names):
        self.offset = offset
        self.child = []
        self.parent = []
        self.depth = []
        self.sample = []
        self.leaf = {}
        stack = [(-1, root)]
        while stack:
            parent, node = stack.pop()
            v = len(self.child)
            self.child.append([])
            self.parent.append(parent)
            self.depth.append(0 if parent < 0 else self.depth[parent] + 1)
            if parent >= 0:
                self.child[parent].append(v)
            if isinstance(node, str):
                if not node or node in self.leaf:
                    raise ValueError("Expected distinct nonempty labels")
                self.leaf[node] = v
                self.sample.append(names.setdefault(node, len(names)))
            else:
                if not isinstance(node, list) or len(node) < 2:
                    raise ValueError("An internal vertex needs at least two children")
                self.sample.append(-1)
                stack.extend((v, c) for c in reversed(node))
        self.preorder = range(len(self.child))
        self.by_id = [-1] * len(names)
        for v in self.leaf.values():
            self.by_id[self.sample[v]] = v
        for v in reversed(self.preorder):
            if self.child[v]:
                self.sample[v] = self.sample[self.child[v][0]]

        self.tour = []
        self.first = []
        path = []
        for v in self.preorder:
            while len(path) > self.depth[v]:
                path.pop()
                self.tour.append(path[-1])
            self.first.append(len(self.tour))
            self.tour.append(v)
            path.append(v)
        self.rmq = RangeMinimum([self.depth[v] for v in self.tour])

    def bases_in(self, other):
        """A clade's extreme leaves determine its lowest common ancestor."""
        lo = [-1] * len(self.child)
        hi = lo.copy()
        base = lo.copy()
        for v in reversed(self.preorder):
            if self.child[v]:
                lo[v] = min(lo[c] for c in self.child[v])
                hi[v] = max(hi[c] for c in self.child[v])
            else:
                lo[v] = hi[v] = other.first[other.by_id[self.sample[v]]]
            base[v] = other.tour[other.rmq.query(lo[v], hi[v])]
        return base

    def link(self, other, edges):
        base = self.bases_in(other)
        requests = [[] for _ in other.preorder]
        for v in self.preorder:
            u = base[v]
            edges[other.offset + u].append(self.offset + v)
            for c in self.child[v]:
                if base[c] != u:
                    requests[base[c]].append((v, other.depth[u] + 1))
        path = [-1] * len(other.child)
        for v in other.preorder:
            path[other.depth[v]] = v
            for source, d in requests[v]:
                edges[self.offset + source].append(other.offset + path[d])


def components(edges):
    """Iterative Kosaraju traversal, numbering sink components first."""
    seen = [False] * len(edges)
    order = []
    reverse = [[] for _ in edges]
    for start, neighbors in enumerate(edges):
        for v in neighbors:
            reverse[v].append(start)
        if seen[start]:
            continue
        stack = [start]
        while stack:
            v = stack.pop()
            if v < 0:
                order.append(~v)
            elif not seen[v]:
                seen[v] = True
                stack.append(~v)
                stack.extend(edges[v])
    number = [-1] * len(edges)
    count = 0
    for start in reversed(order):
        if number[start] >= 0:
            continue
        stack = [start]
        number[start] = count
        while stack:
            v = stack.pop()
            for u in reverse[v]:
                if number[u] < 0:
                    stack.append(u)
                    number[u] = count
        count += 1
    return [count - 1 - c for c in number], count


def group_children(trees, edges, number, count, n):
    """Choose the closest incoming component and group children by signature."""
    parent = [count] * count
    for u, out in enumerate(edges):
        a = number[u]
        for v in out:
            k = number[v]
            if a != k:
                assert a > k
                parent[k] = min(parent[k], a)
    assert parent[-1] == count and all(p < count for p in parent[:-1])
    sample = [-1] * count
    for tree in trees:
        for v in tree.preorder:
            sample[number[tree.offset + v]] = tree.sample[v]
    lookup = [[] for _ in range(n)]
    for k in range(count - 1):
        lookup[sample[k]].append(k)
    keys = [parent]
    for tree in trees:
        top = [-1] * count
        values = [-1] * (count - 1)
        active = []
        for v in tree.preorder:
            while len(active) > tree.depth[v]:
                prev, old = active.pop()
                top[prev] = old
            k = number[tree.offset + v]
            active.append((k, top[k]))
            top[k] = v
            if not tree.child[v]:
                for i in lookup[tree.sample[v]]:
                    values[i] = top[parent[i]]
        keys.append(values)
    # Stable counting sorts use local node labels, with a slot for absence.
    indices = list(range(count - 1))
    for key in reversed(keys):
        buckets = [[] for _ in range(max(key, default=-1) + 2)]
        for i in indices:
            buckets[key[i] + 1].append(i)
        indices = [i for bucket in buckets for i in bucket]
    result = [[] for _ in range(count)]
    last = None
    for i in indices:
        if last is None or any(key[i] != key[last] for key in keys):
            result[parent[i]].append([])
        result[parent[i]][-1].append(i)
        last = i
    return sample, result


@dataclass
class Node:
    mode: str
    children: list[int]


def decompose(inputs):
    if not isinstance(inputs, list) or not inputs:
        raise ValueError("Expected a nonempty list of trees")
    names = {}
    trees = []
    edges = []
    for root in inputs:
        t = TreeIndex(root, len(edges), names)
        if trees and t.leaf.keys() != trees[0].leaf.keys():
            raise ValueError("Trees must have equal leaf sets")
        trees.append(t)
        edges.extend([[c + t.offset for c in children] for children in t.child])
    for t in trees:
        for u in trees:
            if t is not u:
                t.link(u, edges)
    number, count = components(edges)
    n = len(names)
    nodes = []
    sample, children = group_children(trees, edges, number, count, n)
    active = [-1] * count

    def combine(mode, indices):
        if len(indices) == 1:
            return indices[0]
        assert len(indices) >= (3 if mode == "forced" else 2)
        nodes.append(Node(mode, indices))
        return n + len(nodes) - 1

    for k, groups in enumerate(children):
        if not groups:
            active[k] = sample[k]
        else:
            roots = [combine("free", [active[c] for c in group]) for group in groups]
            active[k] = combine("forced", roots)
    assert sum(len(node.children) - 1 for node in nodes) == n - 1
    return list(names), nodes


def minimum(taxa, nodes, weights):
    if (
        not isinstance(weights, dict)
        or weights.keys() != set(taxa)
        or any(type(w) is not int or w < 0 for w in weights.values())
    ):
        raise ValueError("Expected a nonnegative integer weight for each leaf")
    best = None
    for node in nodes:
        if node.mode == "free":
            first = second = None
            for c in node.children:
                if c >= len(taxa):
                    continue
                item = (weights[taxa[c]], c)
                if first is None or item < first:
                    first, second = item, first
                elif second is None or item < second:
                    second = item
            if second is None:
                continue
            choice = [first[1], second[1]]
        else:
            if max(node.children) >= len(taxa):
                continue
            choice = node.children
        score = sum(weights[taxa[c]] for c in choice)
        key = (score, len(choice))
        if best is None or key < best[0]:
            best = (key, choice)
    if best is None:
        assert len(taxa) == 1
        return None
    return {
        "weight": best[0][0],
        "size": best[0][1],
        "cluster": [taxa[c] for c in best[1]],
    }


def schedule(n, nodes):
    """Resolve free pairs immediately and select forced merges by arity."""
    parent = [-1] * (n + len(nodes))
    remaining = []
    waiting = [-1] * len(nodes)
    complete = [-1] * (n + len(nodes))
    steps = []
    for i, node in enumerate(nodes):
        remaining.append(len(node.children))
        for c in node.children:
            assert parent[c] == -1 and c < i + n
            parent[c] = i
    buckets = [[] for _ in range(n + 1)]

    def emit(children):
        steps.append(children)
        return n + len(steps) - 1

    def activate(v, ref):
        while True:
            complete[v] = ref
            p = parent[v]
            if p < 0:
                return None
            remaining[p] -= 1
            if nodes[p].mode == "forced":
                return p if remaining[p] == 0 else None
            if waiting[p] < 0:
                waiting[p] = ref
                return None
            ref = emit([waiting[p], ref])
            if remaining[p]:
                waiting[p] = ref
                return None
            v = n + p

    for x in range(n):
        p = activate(x, x)
        if p is not None:
            buckets[len(nodes[p].children)].append(p)
    for size in range(3, n + 1):
        while buckets[size]:
            p = buckets[size].pop()
            while p is not None:
                if len(nodes[p].children) > size:
                    buckets[len(nodes[p].children)].append(p)
                    break
                refs = [complete[c] for c in nodes[p].children]
                assert min(refs) >= 0
                p = activate(n + p, emit(refs))
    assert complete[-1] == n + len(steps) - 1
    return steps


def solve(data):
    inputs = data["trees"] if "trees" in data else [data["left"], data["right"]]
    taxa, nodes = decompose(inputs)
    weights = data.get("weights", {x: 1 for x in taxa})
    answer = minimum(taxa, nodes, weights)
    steps = schedule(len(taxa), nodes)
    arities = [len(node.children) for node in nodes if node.mode == "forced"]
    assert len(steps) == len(taxa) - 1 - sum(a - 2 for a in arities)
    return {
        "taxa": taxa,
        "minimum": answer,
        "forced_arities": arities,
        "length_including_final_residual_pair": len(steps),
        "steps": steps,
        "decomposition": [vars(node) for node in nodes],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    options = parser.parse_args()
    print(json.dumps(solve(json.loads(options.input.read_text())), indent=2))
