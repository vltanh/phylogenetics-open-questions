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


def universal(taxa):
    """Attach each nonanchor taxon through a choice between the two spines."""
    anchor, *rest = sorted(taxa)
    if not rest:
        return tree_network(anchor)
    net = Network()
    leaves = [net.vertex(label) for label in rest]
    gates = [net.vertex() for _ in rest]
    net.arcs.update(zip(gates, leaves))

    def spine(nodes):
        tip = nodes[-1]
        for node in reversed(nodes[:-1]):
            tip = net.fork(node, tip)
        return tip

    left = spine([net.vertex(anchor), *gates])
    right = spine(gates)
    net.fork(left, right)
    return net


def pairing(macro):
    """Pair exposed leaves when both child subtrees have one."""
    pairs = []

    def visit(branch):
        if isinstance(branch, int):
            return branch
        a, b = map(visit, branch)
        if a is None:
            return b
        if b is None:
            return a
        pairs.append((a, b))
        return None

    unmatched = visit(macro)
    return pairs, unmatched


def bundle_three(net, groups):
    (a,b,c),(d,e,f),(x,y,z)=([net.vertex(t) for t in g] for g in groups)
    gate,h,i,j=(net.vertex() for _ in range(4))
    root=net.fork(net.fork(net.fork(a,h),net.fork(b,gate)),
                  net.fork(net.fork(d,i),net.fork(e,gate)))
    inner=net.fork(net.fork(x,h),net.fork(y,i))
    net.arcs.update([(gate,inner),(h,net.fork(c,j)),(i,net.fork(f,j)),(j,z)])
    return root

def bundle_four(net, groups):
    (a,b,c),(d,e,f),(x,y,z),(u,v,w)=([net.vertex(t) for t in g] for g in groups)
    gate,h,i,j,k=(net.vertex() for _ in range(5))
    root=net.fork(net.fork(net.fork(a,h),net.fork(b,gate)),
                  net.fork(net.fork(d,i),net.fork(e,gate)))
    inner=net.fork(net.fork(net.fork(x,h),net.fork(y,j)),
                   net.fork(net.fork(u,i),net.fork(v,k)))
    net.arcs.update([(gate,inner),(h,net.fork(c,j)),(i,net.fork(f,k)),(j,z),(k,w)])
    return root

def comb_leaves(node):
    """Order the active positions for a caterpillar, outermost first."""
    if isinstance(node, int):
        return [node]
    a, b = node
    if isinstance(b, int):
        a, b = b, a
    if not isinstance(a, int):
        return None
    rest = comb_leaves(b)
    return [a, *rest] if rest is not None else None


def tiled_modules(macro, cap):
    """Use maximal eligible caterpillar clades when their cost meets the lower bound."""
    net = Network()

    def graft(node):
        labels = comb_leaves(node)
        if labels is None or len(labels) > min(4, cap - 1):
            return net.fork(*(graft(child) for child in node))
        if len(labels) == 1:
            return single_module(net, module_leaves(labels[0]))
        if len(labels) == 2:
            return paired_modules(net, *(module_leaves(i) for i in labels))
        labels[0], labels[1] = labels[1], labels[0]
        groups = [module_leaves(i) for i in labels]
        return (bundle_three if len(groups) == 3 else bundle_four)(net, groups)

    graft(macro)
    m = len(net.labels) // 3
    lower = m + (m + cap - 2) // (cap - 1)
    if net.hybrid_count() == lower:
        return net
    if m + (m + 1) // 2 == lower:
        return optimal_modules(macro, 3)
    raise ValueError("No sharp construction for this macro tree at this cap")


def optimal_modules(macro, cap):
    """Return a minimum-cost witness on the proved macro domains."""
    if cap > 3:
        return tiled_modules(macro, cap)
    if cap == 2:
        return module_network(macro, False)
    if cap != 3:
        raise ValueError("Fully ambiguous modules require cap at least 2")
    net = Network()
    pairs, unmatched = pairing(macro)
    ports = {}

    def scaffold(node):
        if not isinstance(node, int):
            return net.fork(*(scaffold(child) for child in node))
        labels = module_leaves(node)
        if node == unmatched:
            return single_module(net, labels)
        a, b, c = (net.vertex(x) for x in labels)
        h, q = net.vertex(), net.vertex()
        net.arcs.update(((h, c), (q, b)))
        ports[node] = q, h
        return net.fork(net.fork(a, h), q)

    scaffold(macro)
    for i, j in pairs:
        qi, hi = ports[i]
        qj, hj = ports[j]
        gate = net.vertex()
        hub = net.fork(hi, hj)
        net.arcs.update(((qi, gate), (qj, gate), (gate, hub)))
    return net
