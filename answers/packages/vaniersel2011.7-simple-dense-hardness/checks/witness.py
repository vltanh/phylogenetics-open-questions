"""Optimal switchings for a pair of rooted binary trees."""

from collections import defaultdict
from dataclasses import dataclass, field
from itertools import combinations

from reduce import clades, hybrid, leaves, node, restrict, shared_proper


@dataclass
class Network:
    root: int
    edges: set[tuple[int, int]] = field(default_factory=set)
    leaf: dict[int, int] = field(default_factory=dict)
    # A switching omits one parent edge at each reticulation.
    omitted: tuple[set, set] = field(default_factory=lambda: (set(), set()))

    def switch(self, i):
        children = defaultdict(list)
        for a, b in self.edges - self.omitted[i]:
            children[a].append(b)
        below = {}
        labels = {v: x for x, v in self.leaf.items()}

        def visit(v):
            if v in labels:
                t = labels[v]
            else:
                subtrees = [visit(y) for y in children[v]]
                kept = [s for s in subtrees if s is not None]
                if not kept:
                    return None
                t = kept[0] if len(kept) == 1 else node(*kept)
            below[v] = leaves(t)
            return t

        return visit(self.root), below

    def insertion(self, i, sibling):
        tree, below = self.switch(i)
        if sibling == leaves(tree):
            return None
        if len(sibling) == 1:
            tip = self.leaf[next(iter(sibling))]
            (edge,) = (e for e in self.edges if e[1] == tip)
            return edge
        choices = [
            (p, v)
            for p, v in self.edges - self.omitted[i]
            if below.get(v) == sibling and below[p] != sibling
        ]
        (edge,) = choices
        return edge

    def splice(self, edge, v):
        if edge is None:
            self.edges.add((v, self.root))
            self.root = v
        else:
            p, u = edge
            self.edges.remove(edge)
            self.edges.update([(p, v), (v, u)])
            for omit in self.omitted:
                if edge in omit:
                    omit.remove(edge)
                    omit.add((v, u))

    def attach(self, x, left, right):
        u = 1 + max([self.root] + [v for p, v in self.edges])
        self.splice(left, u)
        if left == right:
            self.edges.add((u, u + 1))
            self.leaf[x] = u + 1
            return
        self.splice(right, u + 1)
        self.edges.update([(u, u + 2), (u + 1, u + 2), (u + 2, u + 3)])
        self.omitted[0].add((u + 1, u + 2))
        self.omitted[1].add((u, u + 2))
        self.leaf[x] = u + 3

    def check(self, a, b):
        """Check degrees, acyclicity, both displays and any internal bridges."""
        X = leaves(a)
        assert set(self.leaf) == X == leaves(b)
        tips = set(self.leaf.values())
        assert len(tips) == len(X)
        successors = defaultdict(set)
        ancestors = defaultdict(set)
        vertices = {self.root}
        for p, q in self.edges:
            successors[p].add(q)
            ancestors[q].add(p)
            vertices.update([p, q])
        assert tips <= vertices
        waiting = {u: len(ancestors[u]) for u in vertices}
        ready = [self.root]
        seen = set()
        retics = set()
        while ready:
            v = ready.pop()
            assert v not in seen
            seen.add(v)
            deg = (len(ancestors[v]), len(successors[v]))
            if v == self.root:
                assert deg == (0, 2)
            elif v in tips:
                assert deg == (1, 0)
            else:
                assert deg in ((2, 1), (1, 2))
                if deg == (2, 1):
                    retics.add(v)
            for w in successors[v]:
                waiting[w] -= 1
                if not waiting[w]:
                    ready.append(w)
        assert seen == vertices
        for i, t in enumerate((a, b)):
            skip = self.omitted[i]
            assert skip <= self.edges and len(skip) == len(retics)
            assert {y for x, y in skip} == retics
            assert self.switch(i)[0] == t
        if not shared_proper(a, b):
            for p, q in self.edges:
                if q in tips:
                    continue
                reach = {p}
                stack = [p]
                while stack:
                    u = stack.pop()
                    for v in (successors[u] | ancestors[u]) - reach:
                        if (u, v) != (p, q):
                            reach.add(v)
                            stack.append(v)
                assert q in reach
        return len(retics)


def realization(a, b):
    """Construct an optimum network and its embedding choices."""
    X = leaves(a)
    if X != leaves(b) or len(X) < 2:
        raise ValueError("need equal leaf sets of size at least two")
    if len(X) == 2:
        x, y = sorted(X)
        return Network(0, {(0, 1), (0, 2)}, {x: 1, y: 2})
    common = [t for t in clades(a) & clades(b) if len(t) == 2]
    if common:
        x = min(min(t) for t in common)
    else:

        def key(z):
            keep = X - {z}
            return hybrid(restrict(a, keep), restrict(b, keep)), z

        x = min(X, key=key)
    net = realization(restrict(a, X - {x}), restrict(b, X - {x}))

    def attachment(i, t):
        parent = min((s for s in clades(t) if x in s and len(s) > 1), key=len)
        return net.insertion(i, parent - {x})

    net.attach(x, attachment(0, a), attachment(1, b))
    return net


def run():
    from random import Random

    from verify import trees

    random = Random(671)
    for n in range(3, 7):
        rooted = list(trees(set(range(n))))
        pairs = (
            combinations(rooted, 2)
            if n < 6
            else (random.sample(rooted, 2) for _ in range(500))
        )
        for a, b in pairs:
            net = realization(a, b)
            assert net.check(a, b) == hybrid(a, b)
    print("Optimal binary witnesses, switches and prime bridge tests passed")


if __name__ == "__main__":
    run()
