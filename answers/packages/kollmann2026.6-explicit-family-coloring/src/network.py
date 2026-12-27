"""Cherry picking and exact covers for finite rooted phylogenetic networks."""

from dataclasses import dataclass
from functools import cached_property
from itertools import combinations, permutations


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

    def check(self, *, binary=False):
        """Validate a rooted simple network with string vertex identifiers."""
        if not all(isinstance(v, str) for v in self.children):
            raise ValueError("use strings for vertex names")
        indegree = {}
        for v, children in self.children.items():
            indegree[v] = len(self.parents[v])
            a, b = indegree[v], len(children)
            valid = (a == 0 if v == self.root else a == 1) and b != 1
            valid |= v != self.root and a >= 2 and b == 1
            if not valid or (binary and max(a, b) > 2):
                raise ValueError(f"invalid degrees at {v!r}")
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

    def check_binary(self):
        self.check(binary=True)

    @cached_property
    def tree_child(self):
        return all(not children or any(len(self.parents[w]) == 1 for w in children)
                   for children in self.children.values())

    def check_tree_child(self):
        self.check()
        if not self.tree_child:
            raise ValueError("an internal vertex has only reticulate children")

    def normal(self):
        return self.tree_child and all(
            p not in self.descendants(q) and q not in self.descendants(p)
            for r in self.reticulations for p, q in combinations(self.parents[r], 2))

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
        if len(self.parents[px]) >= 2 and (py, px) in self.arcs:
            return (py, px)
        return None

    def pick(self, pair):
        arc = self.removable_arc(*pair)
        return Network(self.root, self.arcs - {arc}).suppress() if arc else self

    @cached_property
    def pairs(self):
        return tuple(pair for pair in permutations(sorted(self.leaves), 2)
                     if self.removable_arc(*pair))

    def reduce(self, sequence):
        current = self
        for pair in sequence:
            current = current.pick(pair)
        return current

    def fill(self, leaf, lower):
        """Substitute lower for leaf without identifying unrelated vertices."""
        if leaf not in self.leaves or (set(self.children) - {leaf}) & lower.children.keys():
            raise ValueError("a free leaf is required")
        rename = {leaf: lower.root}
        above = ((u, rename.get(v, v)) for u, v in self.arcs)
        return Network(rename.get(self.root, self.root), frozenset(above) | lower.arcs)


def represent(tree, target=None):
    """Give internal tree vertices fresh names and trace the selected labels."""
    if any(not isinstance(label, int) or label < 0 for label in tree.labels):
        raise ValueError("the graph conversion expects nonnegative integer labels")
    keep = tree.labels if target is None else frozenset(target)
    if not keep or not keep <= tree.labels:
        raise ValueError("a nonempty subset of the tree labels is required")
    roots = []
    arcs = set()
    for i, node in enumerate(tree.nodes):
        if not isinstance(node, tuple):
            roots.append(str(node) if node in keep else None)
        else:
            x, y = (roots[j] for j in node)
            if x is not None and y is not None:
                name = f"node{i}"
                arcs.update(((name, x), (name, y)))
                roots.append(name)
            else:
                roots.append(x or y)
    return Network(roots[-1], frozenset(arcs))


def diamond():
    """A normal upper graph. The attachment label is 'port'."""
    return Network("r", frozenset({("r", "a"), ("r", "b"), ("a", "h"), ("b", "h"),
                                    ("a", "port"), ("b", "q"), ("h", "p")}))


def reductions(net, *, tree_child=False):
    """Enumerate every effective reducing row, pruning forbidden second coordinates."""
    net.check()
    stack = [(net, (), frozenset())]
    while stack:
        current, prefix, forbidden = stack.pop()
        if not current.arcs:
            yield prefix, current.root
        else:
            for x, y in reversed(current.pairs):
                if y not in forbidden:
                    avoid = forbidden | {x} if tree_child else forbidden
                    stack.append((current.pick((x, y)), prefix + ((x, y),), avoid))


def _parse(net, requests):
    net.check()
    requests = tuple(requests)
    for target, survival in requests:
        target.check()
        if not isinstance(survival, bool) or not target.leaves <= net.leaves:
            raise ValueError("expected (target, mode) with target labels in the reference")
    return requests


def hits(net, row, requests, *, tree_child=False):
    """Return the request bitmask hit by an admissible row. Reject inadmissible rows."""
    row = tuple(row)
    later = {row[-1][1]} if row else set()
    for x, y in reversed(row):
        if x == y or not {x, y} <= net.leaves or y not in later:
            raise ValueError("invalid cherry-picking sequence")
        later.add(x)
    current, forbidden = net, set()
    for x, y in row:
        if tree_child and y in forbidden:
            raise ValueError("reused first coordinate as second coordinate")
        following = current.pick((x, y))
        if following == current:
            raise ValueError("ineffective reference pick")
        current = following
        forbidden.add(x)
    if current.arcs:
        raise ValueError("reference not reduced")
    mask = 0
    for i, (target, mode) in enumerate(requests):
        final = target.reduce(row)
        if not final.arcs and (not mode or final.root == current.root):
            mask |= 1 << i
    return mask


def verify(net, requests, rows, budget, *, tree_child=False):
    """Verify a bounded certificate on a promised list of subnetworks."""
    requests = _parse(net, requests)
    chosen = {tuple(row) for row in rows}
    if len(chosen) > min(budget, len(requests)):
        return False
    covered = 0
    try:
        for row in chosen:
            covered |= hits(net, row, requests, tree_child=tree_child)
    except ValueError:
        return False
    return covered == (1 << len(requests)) - 1


def minimum(net, requests, *, tree_child=False):
    """Find a minimum cover or return None if some request cannot be covered."""
    requests = _parse(net, requests)
    if not requests:
        return ()
    full = (1 << len(requests)) - 1
    choices = {}
    available = 0
    for row, _ in reductions(net, tree_child=tree_child):
        mask = hits(net, row, requests, tree_child=tree_child)
        if mask == full:
            return (row,)
        if mask:
            choices.setdefault(mask, row)
            available |= mask
    if available != full:
        return None
    current, seen = {full: ()}, {full}
    while current:
        following = {}
        for residual, rows in current.items():
            pivot = residual & -residual
            for mask, row in choices.items():
                if mask & pivot:
                    rest = residual & ~mask
                    if not rest:
                        return rows + (row,)
                    if rest not in seen:
                        seen.add(rest)
                        following[rest] = rows + (row,)
        current = following
    raise AssertionError("every request has a row")
