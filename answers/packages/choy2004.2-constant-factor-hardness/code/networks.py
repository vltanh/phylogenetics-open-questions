"""Explicit graph operations for topological and unsubdivided agreement."""

from collections import deque
from functools import lru_cache
from itertools import combinations, product


class Graph:
    def __init__(self):
        self.children = {}
        self.labels = {}
        self.root = None

    def vertex(self, key=None):
        if key is None:
            key = ("internal", len(self.children))
        if key not in self.children:
            self.children[key] = []
        return key

    def leaf(self, label):
        v = self.vertex(("leaf", label))
        self.labels[v] = label
        return v

    def arc(self, x, y):
        self.children[self.vertex(x)].append(self.vertex(y))

    def comb(self, entries):
        root = entries[-1]
        for item in reversed(entries[:-1]):
            v = self.vertex()
            self.arc(v, item)
            self.arc(v, root)
            root = v
        return root

    def parents(self):
        incoming = {x: [] for x in self.children}
        for x, row in self.children.items():
            for y in row:
                incoming[y].append(x)
        return incoming

    def validate(self, tree=False):
        parents = self.parents()
        assert self.root in parents and not parents[self.root]
        assert len(set(self.labels.values())) == len(self.labels)
        for x, row in self.children.items():
            assert len(set(row)) == len(row) <= 2
            assert (not row) == (x in self.labels)
            if x != self.root:
                assert 1 <= len(parents[x]) <= (1 if tree else 2)
                assert (len(parents[x]), len(row)) != (1, 1)
        todo = {x: len(row) for x, row in parents.items()}
        order = [self.root]
        for x in order:
            for y in self.children[x]:
                todo[y] -= 1
                if todo[y] == 0:
                    order.append(y)
        assert len(order) == len(self.children)

    def displayed(self, keep, chosen):
        parents = self.parents()
        assert all(x in parents[y] for y, x in chosen.items())

        def visit(x):
            if x in self.labels:
                a = self.labels[x]
                return ("leaf", a) if a in keep else None
            sides = []
            for y in self.children[x]:
                if chosen.get(y, parents[y][0]) == x:
                    t = visit(y)
                    if t is not None:
                        sides.append(t)
            if len(sides) < 2:
                return sides[0] if sides else None
            return ("fork", *sorted(sides, key=repr))

        return visit(self.root)

    def full_displays(self):
        parents = self.parents()
        hybrids = [x for x in parents if len(parents[x]) == 2]
        keep = set(self.labels.values())
        return {self.displayed(keep, dict(zip(hybrids, row)))
                for row in product(*(parents[x] for x in hybrids))}

    def restriction(self, keep, backward=False):
        if not keep or not keep <= set(self.labels.values()):
            raise ValueError("Use a nonempty subset of the leaf set")
        up = self.parents()
        live = {x for x in self.labels if self.labels[x] in keep}
        queue = list(live)
        for x in queue:
            for y in up[x]:
                if y not in live:
                    live.add(y)
                    queue.append(y)
        out = {x: set(ys) & live for x, ys in self.children.items() if x in live}
        incoming = {x: set(up[x]) for x in out}
        queue = deque(out)
        while queue:
            x = queue.pop() if backward else queue.popleft()
            if x not in out or len(out[x]) != 1 or len(incoming[x]) > 1:
                continue
            y, = out.pop(x)
            incoming[y].remove(x)
            for p in incoming.pop(x):
                out[p].remove(x)
                out[p].add(y)
                incoming[y].add(p)
                queue.append(p)
            queue.append(y)
        return out


def subsets(items):
    items = tuple(sorted(items))
    for size in range(len(items) + 1):
        for subset in combinations(items, size):
            yield frozenset(subset)


def tree_agreement(left, right):
    """Dynamic program with unordered forks and arbitrary suppressed branches."""
    @lru_cache(None)
    def solve(x, y):
        best = int(x[0] == "leaf" and y[0] == "leaf" and x[1] == y[1])
        if x[0] == "fork":
            best = max(best, solve(x[1], y), solve(x[2], y))
        if y[0] == "fork":
            best = max(best, solve(x, y[1]), solve(x, y[2]))
        if x[0] == y[0] == "fork":
            best = max(best, solve(x[1], y[1]) + solve(x[2], y[2]),
                       solve(x[1], y[2]) + solve(x[2], y[1]))
        return best

    result = solve(left, right)
    solve.cache_clear()
    return result


def optimum(left, right):
    return max(tree_agreement(x, y)
               for x, y in product(left.full_displays(), right.full_displays()))


def graft(outer, inner):
    graph = Graph()
    nodes = {}
    for v in outer.children:
        if v not in outer.labels:
            nodes[v] = graph.vertex(("outer", v))
            continue
        a = outer.labels[v]
        branch = {w: graph.leaf((a, inner.labels[w])) if w in inner.labels
                  else graph.vertex(("inner", a, w)) for w in inner.children}
        for w, row in inner.children.items():
            for child in row:
                graph.arc(branch[w], branch[child])
        nodes[v] = branch[inner.root]
    for v, row in outer.children.items():
        for child in row:
            graph.arc(nodes[v], nodes[child])
    graph.root = nodes[outer.root]
    graph.validate()
    return graph
