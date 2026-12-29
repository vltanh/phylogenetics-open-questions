"""Triplet table and graph checks for the reduction from Vertex Cover.

Instance(v, edges, k) uses vertices 0 through v - 1. The default copy count
and ladder length are the values of the reduction. triples() streams the
complete set of demanded triplets. Small fixtures can use shorter ladders.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, product
from random import Random
from sys import setrecursionlimit

from solve import Network, triplet


class Instance:
    def __init__(self, v, edges, k, copies=4, length=None):
        self.v = v
        self.copies = copies
        self.edges = tuple(tuple(e) for e in edges)
        if v < 1 or not 0 <= k <= v or copies < 1:
            raise ValueError("bad vertex count, copy count or cover threshold")
        if any(a == b or min(a, b) < 0 or max(a, b) >= v for a, b in self.edges):
            raise ValueError("expected loopless edges on the named vertex set")
        self.blocks = tuple(product(range(copies), range(v)))
        self.sites = tuple(product(range(2), range(copies), range(v)))
        self.zones = (None, *self.sites)
        self.gates = tuple(product(range(2), range(copies), range(len(self.edges))))
        self.mass = len(self.sites) + len(self.gates)
        self.bound = self.mass + copies * k + 3
        self.length = 5 * self.bound + 4 if length is None else length
        self.static = {pair: i for i, pair in enumerate(product(self.zones, range(self.length)))}
        self.helper = {site: len(self.static) + i for i, site in enumerate(self.sites)}
        self.edge = {key: len(self.static) + len(self.helper) + i for i, key in enumerate(self.gates)}
        self.fixed = {i: pos for pos, i in self.static.items()}
        self.moves = {y: (None, site) for site, y in self.helper.items()}
        self.moves.update({x: (None, (a, i, self.edges[e][0]), (a, i, self.edges[e][1]))
                           for (a, i, e), x in self.edge.items()})
        self.leaves = tuple(range(len(self.static) + self.mass))

    def closeness(self, left, right):
        a, i = left
        b, j = right
        if a == b:
            return 2 + len(self.blocks) + min(i, j)
        if a is None or b is None:
            return 0
        if a[0] != b[0]:
            return 1
        return 2 + min(self.v * a[1] + a[2], self.v * b[1] + b[2])

    def row(self, leaves):
        """Orient a query by comparing backbone positions, without constructing a DAG."""
        a, b, c = leaves
        choices = (triplet(a, b, c), triplet(a, c, b), triplet(b, c, a))
        mobile = [x for x in leaves if x in self.moves]
        if len(mobile) >= 2:
            return set(choices)
        result = set()
        for site in self.moves[mobile[0]] if mobile else (None,):
            pos = {x: self.fixed.get(x, (site, self.length)) for x in leaves}
            result.add(max(choices, key=lambda t: self.closeness(pos[t[0]], pos[t[1]])))
        return result

    def triples(self):
        for row in combinations(self.leaves, 3):
            yield from sorted(self.row(row))

    def witness(self, cover=None):
        """Build an exact network, or a containing network for a supplied cover."""
        g = Builder()

        def group(labels):
            root = labels[-1]
            for a in reversed(labels[:-1]):
                root = g.fork(a, root)
            return root

        zones = {z: group([*(g.handle(self.static[z, i]) for i in range(self.length)),
                           g.handle(("port", z))]) for z in self.zones}
        bundles = [group([zones[a, i, x] for i, x in self.blocks]) for a in range(2)]
        g.root = g.fork(g.handle("out"), g.fork(zones[None], g.fork(*bundles)))
        if cover is None:
            for x, allowed in self.moves.items():
                parents = [("port", z) for z in allowed]
                site = parents[1]
                if len(parents) == 3:
                    site = g.select(("choice", x), parents[1], parents[2])
                g.select(x, parents[0], site)
        else:
            if not all(a in cover or b in cover for a, b in self.edges):
                raise ValueError("not a vertex cover")
            default = g.select("default", "out", ("port", None))
            both = g.select("both", ("port", (0, 0, 0)), ("port", (1, 0, 0)))
            common = g.select("common", default, both)
            for i in range(self.copies):
                for v in sorted(cover):
                    g.select(("pair", i, v), ("port", (0, i, v)), ("port", (1, i, v)))
            for site, y in self.helper.items():
                g.select(y, common, ("port", site))
            for (a, i, e), x in self.edge.items():
                u, v = self.edges[e]
                if u not in cover:
                    u, v = v, u
                g.select(x, ("pair", i, u), self.helper[a, i, v])
        return g.binary(self.leaves)


class Builder:
    def __init__(self):
        self.edges = set()
        self.tips = {}
        self.num = 0

    def vertex(self):
        self.num -= 1
        return self.num

    def fork(self, left, right):
        root = self.vertex()
        self.edges.update(((root, left), (root, right)))
        return root

    def handle(self, key):
        assert key not in self.tips
        self.tips[key] = self.vertex()
        return self.tips[key]

    def select(self, key, left, right):
        join = self.vertex()
        for source in {left, right}:
            stem = self.tips.pop(source)
            self.edges.add((stem, self.handle(source)))
            self.edges.add((stem, join))
        self.edges.add((join, self.handle(key)))
        return key

    def binary(self, leaves):
        """Discard unused outputs, prune unlabelled sinks and suppress unary vertices."""
        names = {self.tips[x]: x for x in leaves}
        parents = {v: set() for v in range(self.num, 0)}
        children = {v: set() for v in parents}
        for u, v in self.edges:
            parents[v].add(u)
            children[u].add(v)
        todo = set(parents)
        while todo:
            v = todo.pop()
            if v not in parents or v in names:
                continue
            if children[v] and not (len(children[v]) == 1 and len(parents[v]) <= 1):
                continue
            for u in parents[v]:
                children[u].remove(v)
                children[u].update(children[v])
            for w in children[v]:
                parents[w].remove(v)
                parents[w].update(parents[v])
            todo.update(parents.pop(v))
            todo.update(children.pop(v))
        root, = [v for v, p in parents.items() if not p]
        assert root == self.root or not children.get(self.root)
        arcs = tuple((names.get(u, u), names.get(v, v))
                     for u, out in children.items() for v in sorted(out))
        result = Network(names.get(root, root), frozenset(leaves), arcs)
        result.check()
        return result


def oracle(network):
    """Trace the deepest lineage upward until a pair coalesces.

    Once a lineage passes a vertex, the remaining lineages are too shallow to
    encounter it. Branching over parents therefore enforces a single switching.
    """
    parents = network.ancestors()

    @lru_cache(None)
    def depth(x):
        return 1 + max((depth(p) for p in parents[x]), default=0)

    age = {v: (depth(v), v) for v in parents}

    def row(leaves):
        out = set()
        stack = [tuple(leaves)]
        seen = set()
        while stack and len(out) < 3:
            a, b, c = state = stack.pop()
            if state in seen:
                continue
            seen.add(state)
            if a == b:
                out.add(triplet(*leaves))
            elif a == c:
                out.add(triplet(leaves[0], leaves[2], leaves[1]))
            elif b == c:
                out.add(triplet(leaves[1], leaves[2], leaves[0]))
            else:
                v = max(state, key=age.__getitem__)
                for p in parents[v]:
                    stack.append(tuple(p if t == v else t for t in state))
        return out

    return row


def descendants(children, node):
    reachable = {node}
    queue = [node]
    for start in queue:
        for child in children[start]:
            if child not in reachable:
                reachable.add(child)
                queue.append(child)
    return reachable


def children_of(net):
    children = {v: [] for v in net.ancestors()}
    for u, v in net.arcs:
        children[u].append(v)
    return children


def rank(net):
    return sum(len(p) == 2 for p in net.ancestors().values())


def trim(net, level):
    """Remove redundant regions of a witness containing an SN-trivial profile."""
    while rank(net) > level:
        parents = net.ancestors()
        children = children_of(net)
        retics = {x for x, p in parents.items() if len(p) == 2}
        for a, b in net.arcs:
            if len(parents[b]) != 1 or not children[b]:
                continue
            below = descendants(children, b)
            if not retics & below or not retics - below:
                continue
            if any(p not in below for v in below - {b} for p in parents[v]):
                continue
            labels = net.leaves & below
            if labels == net.leaves:
                net = Network(b, labels, tuple(e for e in net.arcs if e[0] in below))
            else:
                x, = labels
                arcs = tuple(e for e in net.arcs if e[1] not in below)
                net = Network(net.root, net.leaves, arcs + ((a, x),))
            net.check()
            break
        else:
            raise ValueError("no separating bridge")
    return net


def charge_sets(data, net):
    """Recover a vertex cover in each copy by charging nonterminal joins."""
    net = trim(net, net.level())
    parents = net.ancestors()
    children = children_of(net)
    joins = {v for v, p in parents.items() if len(p) == 2}
    terminals = set()
    for x in data.moves:
        v = x
        while v not in joins:
            v, = parents[v]
        terminals.add(v)
    assert len(terminals) == data.mass
    occupied = {parents[x][0] for x in net.leaves}
    assert len(occupied) == len(net.leaves)
    charged = set()
    for z in data.sites:
        first = set()
        for i in range(data.length):
            (p,) = parents[data.static[z, i]]
            base = p
            while len(parents[base]) == 1 and parents[base][0] in occupied:
                base = parents[base][0]
            if base in first:
                if (joins - terminals) & descendants(children, p):
                    charged.add(z)
                break
            first.add(base)
        else:
            raise ValueError("short ladder contains no side pair")
    assert len(charged) <= 2 * len(joins - terminals)
    covers = []
    for a, i in product(range(2), range(data.copies)):
        cover = {v for b, j, v in charged if a == b and i == j}
        assert all(u in cover or v in cover for u, v in data.edges)
        covers.append(cover)
    best = min(covers, key=len)
    assert data.copies * len(best) + data.mass <= rank(net)
    return best


def decorate(net, x=None):
    """Place a single-exit block above the root or on a pendant arc."""
    s, a, i, j = range(min(net.ancestors()) - 4, min(net.ancestors()))
    target = net.root if x is None else x
    arcs = ((s, a), (s, i), (a, i), (a, j), (i, j), (j, target))
    arcs += tuple((u, s if v == target else v) for u, v in net.arcs)
    result = Network(s if x is None else net.root, net.leaves, arcs)
    result.check()
    return result


def samples(data):
    rng = Random(414)
    for _ in range(100):
        yield tuple(rng.sample(data.leaves, 3))
    mobile = tuple(data.moves)
    for x, zones in data.moves.items():
        # The static pair constrains the lower-bound path at each possible site.
        for z in zones:
            yield x, data.static[z, 0], data.static[z, 1]
            yield x, data.static[z, data.length - 2], data.static[z, data.length - 1]
        for a in (None, *data.sites[:1], *data.sites[-1:]):
            y = rng.choice([v for v in mobile if v != x])
            yield x, y, data.static[a, 0]
    for _ in range(100):
        yield tuple(rng.sample(mobile, 3))


def check_case(data, cover, full_rows=True, switchings=False):
    exact = data.witness()
    easier = data.witness(cover)
    assert rank(exact) <= 2 * data.mass
    assert rank(easier) <= data.mass + data.copies * len(cover) + 3
    assert easier.level() <= data.bound
    assert exact.leaves == easier.leaves == frozenset(data.leaves)
    expected, containing = oracle(exact), oracle(easier)
    rows = combinations(data.leaves, 3) if full_rows else samples(data)
    for row in rows:
        profile = data.row(row)
        assert profile == expected(row)
        assert profile <= containing(row)
    for net in (exact, easier):
        found = charge_sets(data, net)
        if net.level() <= data.bound and data.copies == 4:
            assert len(found) <= (data.bound - data.mass - 3) // data.copies
        if switchings:
            get = oracle(net)
            asserted = set(t for row in combinations(data.leaves, 3) for t in get(row))
            assert net.displayed() == asserted
    if switchings:
        assert set(data.triples()) == exact.displayed()
        for extra in (decorate(easier), decorate(easier, data.leaves[0])):
            assert rank(extra) == rank(easier) + 2 and extra.level() == easier.level()
            trimmed = trim(extra, easier.level())
            assert trimmed.displayed() == easier.displayed()
            assert charge_sets(data, extra) == charge_sets(data, easier)


def verify(exhaustive=False):
    setrecursionlimit(32000)
    edge = [(0, 1)]
    triangle = [(0, 1), (1, 2), (2, 0)]
    check_case(Instance(2, edge, 1, copies=1, length=2), {1}, switchings=True)
    check_case(Instance(3, triangle, 2, copies=1, length=3), {0, 2})
    check_case(Instance(2, edge, 1), {0}, full_rows=False)
    if exhaustive:
        for mask in range(1 << len(triangle)):
            edges = [e for i, e in enumerate(triangle) if mask >> i & 1]
            for bits in range(1 << 3):
                chosen = {i for i in range(3) if bits >> i & 1}
                if all(a in chosen or b in chosen for a, b in edges):
                    check_case(Instance(3, edges, len(chosen), copies=1, length=2), chosen)
        check_case(Instance(3, triangle, 2), {1, 2}, full_rows=False)
        check_case(Instance(4, list(combinations(range(4), 2)), 3), {1, 2, 3}, full_rows=False)
    print("Placement, profile, bridge trimming and charge extraction checks passed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--exhaustive", action="store_true")
    verify(parser.parse_args().exhaustive)
