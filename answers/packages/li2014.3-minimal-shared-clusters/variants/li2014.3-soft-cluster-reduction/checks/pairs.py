"""Find minimum common soft clusters and a longest reduction using one pair graph."""

import argparse
import json
from itertools import combinations
from pathlib import Path

from solve import postorder, profile


def pair(n, a, b):
    """Index an unordered pair in a square array."""
    assert a != b
    return min(a, b) * n + max(a, b)


def implication_graph(trees, index):
    """Each internal clade has an interior node and a slot per external taxon."""
    n = len(index)
    graph = [[] for _ in range(n * n)]
    for tree in trees:
        pending = []
        for node in postorder(tree):
            if isinstance(node, str):
                pending.append(([index[node]], None))
                continue
            children = [pending.pop() for _ in node]
            leaves = [x for block, _ in children for x in block]
            interior = len(graph)
            graph.extend([] for _ in range(n + 1))
            present = bytearray(n)
            for x in leaves:
                present[x] = 1
            for _, sub in children:
                if sub is not None:
                    graph[interior].append(sub)
            for x in range(n):
                if present[x]:
                    continue
                row = graph[interior + 1 + x]
                for block, sub in children:
                    row.append(pair(n, x, block[0]) if sub is None else sub + 1 + x)

            # Each original pair occurs at its lowest common ancestor once per tree.
            for (left, u), (right, v) in combinations(children, 2):
                for a in left:
                    for b in right:
                        p = pair(n, a, b)
                        graph[interior].append(p)
                        if u is not None:
                            graph[p].extend((u, u + 1 + b))
                        if v is not None:
                            graph[p].extend((v, v + 1 + a))
            pending.append((leaves, interior))
    return graph


def components(graph):
    """Iterative Kosaraju traversal with reverse finishing order."""
    rev = [[] for _ in graph]
    for v, row in enumerate(graph):
        for u in row:
            rev[u].append(v)
    seen = bytearray(len(graph))
    order = []
    for start in range(len(graph)):
        if seen[start]:
            continue
        seen[start] = 1
        path = [(start, 0)]
        while path:
            v, i = path.pop()
            if i == len(graph[v]):
                order.append(v)
                continue
            path.append((v, i + 1))
            u = graph[v][i]
            if not seen[u]:
                seen[u] = 1
                path.append((u, 0))

    owner = [-1] * len(graph)
    count = 0
    for start in reversed(order):
        if owner[start] >= 0:
            continue
        owner[start] = count
        stack = [start]
        while stack:
            v = stack.pop()
            for u in rev[v]:
                if owner[u] < 0:
                    owner[u] = count
                    stack.append(u)
        count += 1
    return owner, count


class Sinks:
    """Keep the live sink components of an implication graph under block merges."""

    def __init__(self, graph, n):
        self.n = n
        self.owner, count = components(graph)
        self.pairs = [[] for _ in range(count)]
        for a, b in combinations(range(n), 2):
            self.pairs[self.owner[pair(n, a, b)]].append((a, b))
        self.predecessors = [[] for _ in range(count)]
        self.degree = [0] * count
        for v, row in enumerate(graph):
            p = self.owner[v]
            for u in row:
                r = self.owner[u]
                if p != r:
                    self.predecessors[r].append(p)
                    self.degree[p] += 1
        self.dead = bytearray(count)
        self.label = list(range(n))
        self.blocks = [[i] for i in range(n)]
        self.buckets = [[] for _ in range(n + 1)]
        self.mark = bytearray(2 * n)
        self._prune([], [c for c in range(count) if not self.degree[c]])

    def endpoints(self, c):
        result = []
        for p in self.pairs[c]:
            for a in p:
                label = self.label[a]
                if not self.mark[label]:
                    self.mark[label] = 1
                    result.append(label)
        for x in result:
            self.mark[x] = 0
        return result

    def _prune(self, deaths, zero):
        """Process all deletions before measuring any newly exposed sink."""
        ready = []
        while deaths or zero:
            if deaths:
                c = deaths.pop()
            else:
                c = zero.pop()
                if self.pairs[c]:
                    ready.append(c)
                    continue
            if self.dead[c]:
                continue
            self.dead[c] = 1
            for u in self.predecessors[c]:
                self.degree[u] -= 1
                if not self.degree[u]:
                    zero.append(u)
        for c in ready:
            if not self.dead[c]:
                size = len(self.endpoints(c))
                assert size >= 2
                self.buckets[size].append(c)

    def clusters(self):
        for bucket in self.buckets:
            for c in bucket:
                if not self.dead[c]:
                    yield self.endpoints(c)

    def smallest(self):
        for size, bucket in enumerate(self.buckets):
            while bucket and self.dead[bucket[-1]]:
                bucket.pop()
            if bucket:
                answer = self.endpoints(bucket[-1])
                assert len(answer) == size
                return answer
        return None

    def contract(self, selected):
        """Merge distinct blocks of a stable set and retire all separating pairs."""
        new_label = len(self.blocks)
        merged = []
        deaths = []
        for block in selected:
            part = self.blocks[block]
            assert part
            for x in part:
                self.label[x] = new_label
                for y in merged:
                    deaths.append(self.owner[pair(self.n, x, y)])
            merged.extend(part)
            self.blocks[block] = []
        self.blocks.append(merged)
        self._prune(deaths, [])
        return new_label


def indexed_tree(tree, index):
    pending = []
    for node in postorder(tree):
        if isinstance(node, str):
            pending.append(index[node])
        else:
            pending.append([pending.pop() for _ in node])
    return pending[0]


def descendants(tree):
    stack = [tree]
    while stack:
        item = stack.pop()
        if isinstance(item, int):
            yield item
        else:
            stack.extend(item)


def witness(tree, selected, new_label):
    """Locate the first postorder node covering the selection and replace its chosen children."""
    chosen = bytearray(new_label)
    for label in selected:
        chosen[label] = 1
    stack = [(tree, False)]
    values = []
    groups = None
    while stack:
        node, visited = stack.pop()
        if isinstance(node, int):
            values.append((node, 1, chosen[node]))
        elif not visited:
            stack.append((node, True))
            stack.extend((child, False) for child in reversed(node))
        else:
            children = [values.pop() for _ in node]
            size = sum(s for _, s, _ in children)
            hits = sum(h for _, _, h in children)
            if groups is None and hits == len(selected):
                assert all(h == 0 or h == s for _, s, h in children)
                groups = [list(descendants(t)) for t, _, h in children if h]
                assert len(groups) >= 2
                outside = [t for t, _, h in children if not h]
                reduced = outside + [new_label] if outside else new_label
                values.append((reduced, size - hits + 1, 0))
            else:
                values.append(([t for t, _, _ in children], size, hits))
    assert groups is not None
    return values[0][0], groups


def solve(data):
    trees, labels, index = profile(data)
    n = len(labels)
    weights = data.get("weights", {x: 1 for x in labels})
    if (
        not isinstance(weights, dict)
        or set(weights) != set(labels)
        or any(type(x) is not int or x < 0 for x in weights.values())
    ):
        raise ValueError("supply a nonnegative integer weight per taxon")
    state = Sinks(implication_graph(trees, index), n)
    initial = [[labels[i] for i in group] for group in state.clusters()]
    if initial:
        minimum = len(initial[0])
        weighted = min(
            initial, key=lambda group: (sum(weights[x] for x in group), len(group))
        )
    else:
        minimum = weighted = None
    current = [indexed_tree(tree, index) for tree in trees]
    reductions = []
    for _ in range(n - 1):
        selected = state.smallest()
        if selected is None:
            break
        new_label = state.contract(selected)
        witnesses = []
        for i, tree in enumerate(current):
            current[i], groups = witness(tree, selected, new_label)
            witnesses.append(groups)
        reductions.append(
            {
                "selected": selected,
                "new_label": new_label,
                "sibling_groups": witnesses,
                "taxa": [labels[x] for x in state.blocks[new_label]],
            }
        )
    assert len(state.blocks[-1]) == n
    return {
        "taxa": labels,
        "minimum_size": minimum,
        "minimum_clusters": [c for c in initial if len(c) == minimum],
        "inclusion_minimal_clusters": initial,
        "minimum_weight_cluster": weighted,
        "minimum_weight": sum(weights[x] for x in weighted) if weighted else None,
        "reductions": reductions,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(solve(json.loads(args.input.read_text())), indent=2))
