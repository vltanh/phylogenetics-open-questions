"""Cherry picking and switching for small rooted phylogenetic networks."""

from dataclasses import dataclass
from functools import cache, cached_property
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
        return tuple(sorted(v for v, parents in self.parents.items() if len(parents) >= 2))

    def descendants(self, start):
        seen, stack = set(), list(self.children[start])
        while stack:
            v = stack.pop()
            if v not in seen:
                seen.add(v)
                stack.extend(self.children[v])
        return seen

    def validate(self):
        """Check simplicity, rooted acyclicity, and the phylogenetic degrees."""
        if self.parents[self.root]:
            raise ValueError("incoming arc at root")
        if self.descendants(self.root) != set(self.children) - {self.root}:
            raise ValueError("not rooted")
        for v, children in self.children.items():
            incoming = len(self.parents[v])
            if v in self.descendants(v):
                raise ValueError("directed cycle")
            if (len(children) == 1) != (incoming >= 2):
                raise ValueError(f"invalid degrees at {v}")
        return self

    def check_tree_child(self):
        for v, children in self.children.items():
            parents = self.parents[v]
            expected = {(0, 2)} if v == self.root else {(1, 0), (1, 2), (2, 1)}
            assert (len(parents), len(children)) in expected
            assert not children or any(len(self.parents[w]) == 1 for w in children)
            assert v not in self.descendants(v)
        assert self.descendants(self.root) == set(self.children) - {self.root}

    def normal(self):
        return all(p not in self.descendants(q) and q not in self.descendants(p)
                   for r in self.reticulations for p, q in permutations(self.parents[r], 2))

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

    def removable_arc(self, x, y, allow_root=True):
        if x == y or not {x, y} <= self.leaves or len(self.leaves) < 2:
            return None
        px, = self.parents[x]
        py, = self.parents[y]
        if px == py:
            return (px, x)
        if (allow_root or py != self.root) and len(self.parents[px]) >= 2 and (py, px) in self.arcs:
            return (py, px)
        return None

    def pick(self, pair, allow_root=True):
        arc = self.removable_arc(*pair, allow_root=allow_root)
        return Network(self.root, self.arcs - {arc}).suppress() if arc else self

    @cached_property
    def pairs(self):
        return tuple(pair for pair in permutations(sorted(self.leaves), 2)
                     if self.removable_arc(*pair))

    def moves(self, allow_root=True):
        return self.pairs if allow_root else tuple(p for p in self.pairs
                                                  if self.removable_arc(*p, allow_root=False))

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
        for choice in product(*(self.parents[r] for r in self.reticulations)):
            discarded = {(u, r) for r, keep_parent in zip(self.reticulations, choice, strict=True)
                         for u in self.parents[r] if u != keep_parent}
            tree = Network(self.root, self.arcs - discarded)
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


def spine(m):
    """One shortcut and one omitted leaf. The target has m leaves."""
    spine_nodes = ["root"] + [f"p{i}" for i in range(1, m)] + ["bottom"]
    children = {u: [v] for u, v in zip(spine_nodes, spine_nodes[1:])}
    children["root"].append("r")
    for i in range(1, m):
        children[f"p{i}"].append(f"a{i}")
    children["bottom"] = ["r", "y"]
    children["r"] = ["x"]
    target = {f"p{i}": [f"a{i}", f"p{i + 1}" if i < m - 1 else "x"]
              for i in range(1, m)}
    return arcs("root", children), arcs("p1", target)


def normal_witness():
    network = arcs("root", {
        "root": ["A", "q2"], "A": ["a", "q1"],
        "q1": ["r1", "p2"], "q2": ["r2", "p1"],
        "p1": ["r1", "y1"], "p2": ["r2", "y2"],
        "r1": ["x1"], "r2": ["x2"],
    })
    target = arcs("t", {"t": ["v", "x1"], "v": ["a", "x2"]})
    return network, target


def syntactic_cps(sequence):
    return all(y == sequence[-1][1] or any(y == z for z, _ in sequence[i + 1:])
               for i, (_, y) in enumerate(sequence))


@cache
def min_reductions(net, allow_root=True):
    """All effective complete sequences of a small network."""
    if not net.arcs:
        return ((),)
    return tuple((pick,) + suffix for pick in net.moves(allow_root)
                 for suffix in min_reductions(net.pick(pick, allow_root), allow_root))


def apply(net, sequence, allow_root=True):
    for pick in sequence:
        net = net.pick(pick, allow_root)
    return net


@cache
def one_row(net, allow_root=True):
    if not net.arcs:
        return ()
    for p in net.moves(allow_root):
        suffix = one_row(net.pick(p, allow_root), allow_root)
        if suffix is not None:
            return (p,) + suffix
    return None


@cache
def common_minimal(net, target, allow_root=True):
    """Direct simultaneous reduction with no assumption of orchardness."""
    if not target.arcs:
        return one_row(net, allow_root)
    if not target.leaves <= net.leaves:
        return None
    for pick in net.moves(allow_root):
        suffix = common_minimal(net.pick(pick, allow_root), target.pick(pick, allow_root),
                                allow_root)
        if suffix is not None:
            return (pick,) + suffix
    return None
