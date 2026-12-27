"""Cherry picking and switching for small rooted binary networks."""

from dataclasses import dataclass
from functools import cached_property
from itertools import permutations, product


@dataclass(frozen=True)
class Network:
    root: str
    arcs: frozenset

    @cached_property
    def children(self):
        result = {self.root: set()}
        for u, v in self.arcs:
            result.setdefault(u, set()).add(v)
            result.setdefault(v, set())
        return result

    @cached_property
    def parents(self):
        result = {v: [] for v in self.children}
        for u, v in sorted(self.arcs):
            result[v].append(u)
        return result

    @cached_property
    def leaves(self):
        return frozenset(v for v, children in self.children.items() if not children)

    @cached_property
    def reticulations(self):
        return tuple(sorted(v for v, parents in self.parents.items() if len(parents) == 2))

    def descendants(self, start):
        seen, stack = set(), list(self.children[start])
        while stack:
            v = stack.pop()
            if v not in seen:
                seen.add(v)
                stack.extend(self.children[v])
        return seen

    def check_binary(self):
        """Validate a rooted simple binary DAG with string vertex identifiers."""
        if not all(isinstance(v, str) for v in self.children):
            raise ValueError("use strings for vertex names")
        indegree = {}
        for v, children in self.children.items():
            indegree[v] = len(self.parents[v])
            expected = {(0, 0), (0, 2)} if v == self.root else {(1, 0), (1, 2), (2, 1)}
            if (indegree[v], len(children)) not in expected:
                raise ValueError(f"invalid binary degrees at {v!r}")
        pending, seen = [self.root], 0
        while pending:
            u = pending.pop()
            seen += 1
            for v in self.children[u]:
                indegree[v] -= 1
                if indegree[v] == 0:
                    pending.append(v)
        if seen != len(indegree):
            raise ValueError("expected an acyclic graph reachable from the root")

    @cached_property
    def tree_child(self):
        return all(not children or any(len(self.parents[w]) == 1 for w in children)
                   for children in self.children.values())

    def check_tree_child(self):
        self.check_binary()
        if not self.tree_child:
            raise ValueError("an internal vertex has only reticulate children")

    def normal(self):
        return self.tree_child and all(
            p not in self.descendants(q) and q not in self.descendants(p)
            for p, q in (self.parents[r] for r in self.reticulations))

    def suppress(self):
        arcs, root = set(self.arcs), self.root
        while True:
            net = Network(root, frozenset(arcs))
            if len(net.children[root]) == 1:
                child, = net.children[root]
                arcs.remove((root, child))
                root = child
                continue
            unary = next((v for v in net.children
                          if len(net.parents[v]) == len(net.children[v]) == 1), None)
            if unary is None:
                return net
            parent, = net.parents[unary]
            child, = net.children[unary]
            arcs.remove((parent, unary))
            arcs.remove((unary, child))
            arcs.add((parent, child))

    def removable_arc(self, x, y):
        if x == y or not {x, y} <= self.leaves or len(self.leaves) < 2:
            return None
        px, = self.parents[x]
        py, = self.parents[y]
        if px == py:
            return (px, x)
        if len(self.parents[px]) == 2 and (py, px) in self.arcs:
            return (py, px)
        return None

    def pick(self, pair):
        arc = self.removable_arc(*pair)
        return Network(self.root, self.arcs - {arc}).suppress() if arc else self

    @cached_property
    def pairs(self):
        return tuple(pair for pair in permutations(sorted(self.leaves), 2)
                     if self.removable_arc(*pair))

    def tree_key(self, vertex=None):
        if vertex is None:
            assert not self.reticulations
            vertex = self.root
        if vertex in self.leaves:
            return vertex
        children = sorted(self.tree_key(child) for child in self.children[vertex])
        return "(" + ",".join(children) + ")"

    def restrictions(self, leaves):
        assert leaves and leaves <= self.leaves
        for choice in product(range(2), repeat=len(self.reticulations)):
            discarded = {(self.parents[r][i], r)
                         for r, i in zip(self.reticulations, choice, strict=True)}
            tree = Network(self.root, self.arcs - discarded).suppress()
            keep = set()
            for leaf in leaves:
                while leaf != tree.root:
                    parent, = tree.parents[leaf]
                    keep.add((parent, leaf))
                    leaf = parent
            yield Network(tree.root, frozenset(keep)).suppress()


def arcs(root, children):
    return Network(root, frozenset((u, v) for u, child_list in children.items()
                                   for v in child_list))
