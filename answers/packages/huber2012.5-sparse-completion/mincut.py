"""Polynomial reconstruction from minimum cuts of weighted root units."""
from collections import defaultdict, deque
from itertools import combinations

from grammar import bridge, cons, cycle, labels, relabel, root, sides, tip, union
from solve import check


def minimum_cut(xs, rows):
    capacity = defaultdict(int)
    for triple, t, w in rows:
        if triple <= xs:
            for unit in t[1]:
                group = labels(unit)
                for a, b in combinations(group, 2):
                    c = w * (2 if len(group) == 2 else 1)
                    capacity[a, b] += c
                    capacity[b, a] += c
    start = min(xs)

    def flow(end):
        residual, total = capacity.copy(), 0
        while True:
            parent, queue = {start: None}, deque([start])
            while queue and end not in parent:
                a = queue.popleft()
                for b in sorted(xs):
                    if b not in parent and residual[a, b] > 0:
                        parent[b] = a
                        queue.append(b)
            if end not in parent:
                return total, frozenset(parent)
            path, x = [], end
            while x != start:
                path.append((parent[x], x))
                x = parent[x]
            delta = min(residual[e] for e in path)
            total += delta
            for a, b in path:
                residual[a, b] -= delta
                residual[b, a] += delta

    return min((flow(x) for x in sorted(xs - {start})), key=lambda r: r[0])


def greedy(taxa, data):
    ground = frozenset(taxa)
    rows = check(ground, data)

    def build(xs):
        if len(xs) == 1:
            return tip(min(xs))
        _, left = minimum_cut(xs, rows)
        a, b = build(left), build(xs - left)
        u, v = bridge(a), bridge(b)
        options = (root(union(u, v)),
                   root(cycle(u, sides(cons(v)))),
                   root(cycle(v, sides(cons(u)))),
                   root(union(u if len(left) == 1 else a[1],
                              v if len(xs-left) == 1 else b[1])))

        def loss(tree):
            return sum(w for triple, t, w in rows
                       if triple <= xs and relabel(tree, {x: x for x in triple}) != t)

        return min(options, key=loss)

    return build(ground)
