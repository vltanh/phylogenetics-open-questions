"""Weighted Min-Cut-Split, using augmenting paths for positive integral weights."""
from collections import Counter, deque
from itertools import combinations


def minimum_cut(labels, weights):
    # A minimum global cut separates s from at least one t.
    s = min(labels)
    best_value, best_side = None, None
    for t in sorted(labels - {s}):
        capacity = Counter()
        for (a,b),w in weights.items():
            capacity[a,b] += w
            capacity[b,a] += w
        flow = 0
        while True:
            parent = {s: None}
            queue = deque([s])
            while queue and t not in parent:
                a = queue.popleft()
                for b in labels:
                    if b not in parent and capacity[a,b] > 0:
                        parent[b] = a
                        queue.append(b)
            if t not in parent:
                break
            path = []
            b = t
            while b != s:
                a = parent[b]
                path.append((a,b))
                b = a
            aug = min(capacity[a,b] for a,b in path)
            for a,b in path:
                capacity[a,b] -= aug
                capacity[b,a] += aug
            flow += aug
        if best_value is None or flow < best_value:
            best_value, best_side = flow, set(parent)
    return best_side


def mincut_tree(labels, weighted):
    labels = set(labels)
    if len(labels) == 1:
        return next(iter(labels))
    weights = Counter()
    for (triple, want),w in weighted.items():
        pair, = combinations(sorted(set(triple)-{want}),2)
        weights[pair] += w
    side = minimum_cut(labels,weights)
    def solve(block):
        return mincut_tree(block,{c:w for c,w in weighted.items() if set(c[0]) <= block})
    return solve(side),solve(labels-side)
