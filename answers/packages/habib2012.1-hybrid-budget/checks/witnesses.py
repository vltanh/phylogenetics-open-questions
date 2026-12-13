"""Explicit small binary networks, BUILD, and the objective-preserving reduction."""

from dataclasses import dataclass, field
from itertools import combinations, product


def triplet(a, b, out):
    return min(a, b), max(a, b), out


@dataclass
class Network:
    arcs: set = field(default_factory=set)
    labels: dict = field(default_factory=dict)
    size: int = 0

    def vertex(self, label=None):
        node = self.size
        self.size += 1
        if label is not None:
            self.labels[node] = label
        return node

    def fork(self, left, right):
        node = self.vertex()
        self.arcs.update(((node, left), (node, right)))
        return node

    def parents(self):
        parents = [[] for _ in range(self.size)]
        for u, v in self.arcs:
            parents[v].append(u)
        return parents

    def check(self):
        parents = self.parents()
        children = [0] * self.size
        for u, _ in self.arcs:
            children[u] += 1
        roots = [v for v, ps in enumerate(parents) if not ps]
        assert len(roots) == 1
        root = roots[0]
        assert len(set(self.labels.values())) == len(self.labels)
        for node, ps in enumerate(parents):
            if self.size == 1:
                assert node in self.labels and not ps and not children[node]
            elif node == root:
                assert children[node] == 2 and node not in self.labels
            elif node in self.labels:
                assert len(ps) == 1 and children[node] == 0
            else:
                assert (len(ps), children[node]) in ((1, 2), (2, 1))

        def visit(node, todo):
            assert node not in todo
            for parent in parents[node]:
                visit(parent, todo | {node})

        for node in range(self.size):
            visit(node, set())
        return root

    def hybrid_count(self):
        return sum(len(ps) == 2 for ps in self.parents())

    def level(self):
        """Remove bridges by deletion and count hybrids in each remaining component."""
        parents = self.parents()
        adjacent = [set() for _ in parents]
        for u, v in self.arcs:
            adjacent[u].add(v)
            adjacent[v].add(u)

        def reachable(start, skip=None, allowed=None):
            seen = {start}
            pending = [start]
            while pending:
                u = pending.pop()
                for v in adjacent[u] - seen:
                    if skip == frozenset((u, v)):
                        continue
                    if allowed is not None and frozenset((u, v)) not in allowed:
                        continue
                    seen.add(v)
                    pending.append(v)
            return seen

        nonbridges = {frozenset((u, v)) for u, v in self.arcs
                      if v in reachable(u, frozenset((u, v)))}
        return max(sum(len(parents[v]) == 2 for v in reachable(u, allowed=nonbridges))
                   for u in range(self.size))

    def displays(self):
        """Use MRCA depths in every switching, retaining unary vertices."""
        self.check()
        parents = self.parents()
        choices = [sorted(ps) if ps else [None] for ps in parents]
        taxa = sorted(self.labels.items())
        displayed = set()
        for selected in product(*choices):
            paths = {}
            for node, _ in taxa:
                path = []
                while node is not None:
                    path.append(node)
                    node = selected[node]
                paths[path[0]] = set(path)
            for ((a, x), (b, y), (c, z)) in combinations(taxa, 3):
                xy = len(paths[a] & paths[b])
                xz = len(paths[a] & paths[c])
                yz = len(paths[b] & paths[c])
                if xy > max(xz, yz):
                    displayed.add(triplet(x, y, z))
                elif xz > max(xy, yz):
                    displayed.add(triplet(x, z, y))
                else:
                    assert yz > max(xy, xz)
                    displayed.add(triplet(y, z, x))
        return displayed


def single_module(net, taxa):
    a, b, c = (net.vertex(t) for t in taxa)
    gate = net.vertex()
    hybrid = net.vertex()
    p = net.fork(a, hybrid)
    q = net.fork(b, gate)
    fork = net.fork(p, q)
    net.arcs.update(((gate, hybrid), (hybrid, c)))
    return net.fork(fork, gate)


def paired_modules(net, first, second):
    a, b, c, d, e, f = (net.vertex(t) for t in (*first, *second))
    gate, hybrid1, hybrid2 = (net.vertex() for _ in range(3))
    fork1 = net.fork(net.fork(a, hybrid1), net.fork(b, gate))
    fork2 = net.fork(net.fork(d, hybrid2), net.fork(e, gate))
    mobile = net.fork(hybrid1, hybrid2)
    net.arcs.update(((gate, mobile), (hybrid1, c), (hybrid2, f)))
    return net.fork(fork1, fork2)


def module_leaves(module):
    return tuple(3 * module + j for j in range(3))


def module_network(macro, pair_cherries):
    net = Network()

    def attach(node):
        if isinstance(node, int):
            return single_module(net, module_leaves(node))
        left, right = node
        if pair_cherries and isinstance(left, int) and isinstance(right, int):
            return paired_modules(net, module_leaves(left), module_leaves(right))
        return net.fork(attach(left), attach(right))

    attach(macro)
    return net


def tree_network(tree):
    net = Network()

    def attach(node):
        if isinstance(node, int):
            return net.vertex(node)
        left, right = node
        return net.fork(attach(left), attach(right))

    attach(tree)
    return net


def macro_profile(macro):
    tree = tree_network(macro)
    positions = set(tree.labels.values())
    table = tree.displays()
    result = set()
    for a, b, c in combinations(sorted(3 * i + j for i in positions for j in range(3)), 3):
        i, j, l = a // 3, b // 3, c // 3
        if i == j == l:
            result.update((triplet(a, b, c), triplet(a, c, b), triplet(b, c, a)))
        elif i == j:
            result.add(triplet(a, b, c))
        elif j == l:
            result.add(triplet(b, c, a))
        else:
            for u, v, w in ((a, b, c), (a, c, b), (b, c, a)):
                if triplet(u // 3, v // 3, w // 3) in table:
                    result.add(triplet(u, v, w))
    return result


def restrict(table, taxa):
    return {t for t in table if all(x in taxa for x in t)}


def sn_sets(table, taxa):
    """Generate every SN-set by singleton, whole-set, and pair closures."""
    sets = {frozenset(taxa)} | {frozenset((x,)) for x in taxa}
    for pair in combinations(sorted(taxa), 2):
        closure = set(pair)
        previous = -1
        while previous != len(closure):
            previous = len(closure)
            for a, b, c in table:
                if c in closure:
                    if a in closure:
                        closure.add(b)
                    if b in closure:
                        closure.add(a)
        sets.add(frozenset(closure))
    return sets


def build(table, taxa):
    """Aho's BUILD, with the resulting component split refined to binary."""
    if len(taxa) == 1:
        return next(iter(taxa))
    components = {x: {x} for x in taxa}
    for a, b, _ in table:
        merged = components[a] | components[b]
        for x in merged:
            components[x] = merged
    blocks = sorted({tuple(sorted(c)) for c in components.values()})
    if len(blocks) == 1:
        return None
    children = [build(restrict(table, c), c) for c in blocks]
    if None in children:
        return None
    result = children[0]
    for child in children[1:]:
        result = (result, child)
    return result


def reduction_steps(table, taxa):
    """Yield every contraction together with its graft for lifting."""
    hierarchy = sorted(sn_sets(table, taxa), key=lambda s: (-len(s), tuple(sorted(s))))
    for block in hierarchy:
        if len(block) < 2:
            continue
        tree = build(restrict(table, block), block)
        if tree is None:
            continue
        outside = {t for t in table if sum(x in block for x in t) == 1}
        for representative in sorted(block):
            if all(triplet(*(representative if x in block else x for x in t)) in table
                   for t in outside):
                remaining = taxa - (block - {representative})
                yield restrict(table, remaining), remaining, (representative, tree)


def reduction(table, taxa):
    """Return the reduced profile and the stored tree substitutions."""
    taxa, table = set(taxa), set(table)
    replacements = []
    while len(taxa) > 1:
        step = next(reduction_steps(table, taxa), None)
        if step is None:
            break
        table, taxa, replacement = step
        replacements.append(replacement)
    return table, taxa, replacements

def lift(net, replacements):
    for representative, tree in reversed(replacements):
        old_leaf = next(node for node, name in net.labels.items() if name == representative)
        del net.labels[old_leaf]

        def graft(node, branch):
            if isinstance(branch, int):
                net.labels[node] = branch
            else:
                for child in branch:
                    v = net.vertex()
                    net.arcs.add((node, v))
                    graft(v, child)

        graft(old_leaf, tree)
    return net
