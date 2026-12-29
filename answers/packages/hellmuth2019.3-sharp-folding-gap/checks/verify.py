"""Independent finite tests of the network, reconciliation and display definitions."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product

PLANT = "rho"


def edge_list(rows):
    return [(u, v) for u, children in rows.items() for v in children]


class Network:
    def __init__(self, edges, species):
        self.arcs = Counter(edges)
        self.species = frozenset(species)
        self.vertices = set().union(*self.arcs)
        self.out = {v: [] for v in self.vertices}
        self.inc = {v: [] for v in self.vertices}
        for u, v in self.arcs.elements():
            self.out[u].append(v)
            self.inc[v].append(u)
        assert not self.inc[PLANT]
        self.top, = self.out[PLANT]
        assert self.inc[self.top] == [PLANT]
        assert len(self.out[self.top]) >= 2
        self.hybrids = {v for v in self.vertices if len(self.inc[v]) >= 2}
        self.trees = {v for v in self.vertices if len(self.out[v]) >= 2}
        assert self.vertices == {PLANT} | self.species | self.hybrids | self.trees
        for v in self.vertices - {PLANT}:
            i, j = len(self.inc[v]), len(self.out[v])
            if v in self.species:
                assert (i, j) == (1, 0)
            elif v in self.hybrids:
                assert j == 1
            else:
                assert i == 1 and j >= 2

        # Process available sinks in rounds. A nonempty stalled set contains a cycle.
        self.reach = {}
        while self.reach.keys() != self.vertices:
            layer = [v for v in self.vertices - self.reach.keys()
                     if all(w in self.reach for w in self.out[v])]
            assert layer, self.arcs
            for v in layer:
                self.reach[v] = {v}.union(*(self.reach[w] for w in self.out[v]))
        assert self.reach[PLANT] == self.vertices

    def binary(self):
        return all(len(self.inc[v]) <= 2 and len(self.out[v]) <= 2 for v in self.vertices)

    def simple(self):
        return max(self.arcs.values()) == 1

    def terminal(self):
        return all(self.out[v][0] in self.species for v in self.hybrids)

    def costs(self):
        def together(u, v):
            for removed in self.vertices - {u, v}:
                seen = {u}
                todo = [u]
                while todo:
                    x = todo.pop()
                    for y in self.inc[x] + self.out[x]:
                        if y != removed and y not in seen:
                            todo.append(y)
                            seen.add(y)
                if v not in seen:
                    return False
            return True

        h = len(self.hybrids)
        excess = sum(len(self.inc[v]) - 1 for v in self.hybrids)
        compatible = {frozenset(pair) for pair in combinations(self.hybrids, 2)
                      if together(*pair)}
        level = next(k for k in range(h, -1, -1) for block in combinations(self.hybrids, k)
                     if all(frozenset(pair) in compatible for pair in combinations(block, 2)))
        return (h, excess, len(self.trees), len(self.vertices), self.arcs.total(), level)

    def cleaned(self):
        reduced = set(self.arcs)
        for a in self.species:
            region = {v for v in self.vertices - self.species
                      if self.reach[v] & self.species == {a}}
            if not region:
                continue
            incoming = {u for v in region for u in self.inc[v] if u not in region}
            assert incoming
            reduced = {(u, v) for u, v in reduced if not {u, v} & region}
            if len(incoming) == 1:
                reduced.add((next(iter(incoming)), a))
            else:
                reduced.update((u, "h" + a) for u in incoming)
                reduced.add(("h" + a, a))
        return Network(reduced, self.species)

    def opening(self):
        """Read the mixed tree with one gene per attachment incidence."""
        assert self.simple() and self.terminal()

        def visit(v):
            if v in self.species:
                return v
            if v in self.hybrids:
                return self.out[v][0]
            return ("d", v, *(visit(w) for w in self.out[v]))

        return visit(self.top)

    def clusters(self):
        below = sorted(self.vertices, key=lambda u: len(self.reach[u]))
        kept = below[:-1]
        assert below[-1] == PLANT
        result = set()
        for choices in product(*(set(self.inc[v]) for v in kept)):
            labels = defaultdict(set)
            for v, p in zip(kept, choices):
                if v in self.species:
                    labels[v].add(v)
                if len(labels[v]) >= 2:
                    result.add(frozenset(labels[v]))
                labels[p].update(labels[v])
        return result

    def displays(self):
        return {(frozenset(pair), c) for group in self.clusters()
                for pair in combinations(group, 2) for c in self.species - group}

    def reconciles(self, gene):
        """Propagate sets of feasible vertex and arc locations from the leaves."""
        @cache
        def locations(t):
            if isinstance(t, str):
                return {(t, t)}
            event, _, *children = t
            duplication = event == "d"
            possible = [locations(child) for child in children]
            candidates = self.arcs if duplication else [(v, v) for v in self.trees]
            legal = set()
            for tail, head in candidates:
                feasible = []
                for child_locs in possible:
                    heads = {v for u, v in child_locs
                             if (duplication and (tail, head) == (u, v))
                             or (u in self.reach[head] and
                                 (duplication or u != v or head != u))}
                    if not heads:
                        break
                    feasible.append(heads)
                if len(feasible) != len(children):
                    continue
                if duplication:
                    legal.add((tail, head))
                    continue
                # Keep a single placement when the two indices coincide.
                routes = [{x: {w for w in self.out[head] if x in self.reach[w]}
                           for x in heads} for heads in feasible]
                if any(len(branches) >= 2 for route in routes for branches in route.values()):
                    legal.add((head, head))
                elif any(left and right and len(left | right) >= 2
                         for r, s in combinations(routes, 2)
                         for left in r.values() for right in s.values()):
                    legal.add((head, head))
            return legal

        return bool(locations(gene))


def leaves(tree):
    if isinstance(tree, str):
        return [tree]
    return [a for child in tree[2:] for a in leaves(child)]


def internal(tree):
    if isinstance(tree, tuple):
        yield tree
        for child in tree[2:]:
            yield from internal(child)


def informative(tree):
    requested = set()
    for kind, _, *children in internal(tree):
        if kind == "s":
            sets = [frozenset(leaves(child)) for child in children]
            assert len(set(sets)) >= 2
            for i, group in enumerate(sets):
                for pair in combinations(group, 2):
                    for j, others in enumerate(sets):
                        if i != j:
                            requested.update((frozenset(pair), c) for c in others - set(pair))
    return requested


def raw(tree):
    """Identify terminal arcs after subdivision, retaining parallel incoming arcs."""
    counts = Counter(leaves(tree))
    edges = [(PLANT, tree[1])]
    names = set()
    for event, node, *children in internal(tree):
        assert event in {"s", "d"} and len(children) >= 2 and node not in names
        names.add(node)
        for child in children:
            if isinstance(child, str):
                edges.append((node, "h" + child if counts[child] >= 2 else child))
            else:
                edges.append((node, child[1]))
    edges.extend(("h" + a, a) for a in counts if counts[a] >= 2)
    return Network(edges, counts)


def direct(tree):
    """Independently attach mixed sites to leaves or terminal hybrids."""
    edges = [(PLANT, tree[1])]
    sites = defaultdict(set)
    for _, node, *children in internal(tree):
        labels = [set(leaves(t)) for t in children]
        if len(set.union(*labels)) < 2:
            continue
        for t, group in zip(children, labels):
            if len(group) >= 2:
                edges.append((node, t[1]))
            else:
                sites[next(iter(group))].add(node)
    for a, parents in sites.items():
        joint = "h" + a if len(parents) > 1 else a
        edges.extend((p, joint) for p in parents)
        if joint != a:
            edges.append((joint, a))
    return Network(edges, sites)


def check_opening(host):
    opened = host.opening()
    assert len(leaves(opened)) == len(host.species) + host.costs()[1]
    assert raw(opened).cleaned().arcs == host.arcs

    def repeat(t):
        if isinstance(t, str):
            return ("d", "duplicate", t, t, t)
        return (*t[:2], repeat(t[2]), *t[3:])

    assert raw(repeat(opened)).cleaned().arcs == host.arcs


def check_fold(tree, displays=True):
    host = raw(tree).cleaned()
    assert host.simple() and host.terminal()
    assert host.arcs == direct(tree).arcs
    assert host.reconciles(tree)
    check_opening(host)
    if displays:
        expected = set()
        count = Counter(leaves(tree))
        for t in internal(tree):
            subtree = Counter(leaves(t))
            outside = count - subtree
            for k in range(2, len(subtree) + 1):
                expected.update(frozenset(group) for group in combinations(subtree, k)
                                if count.keys() - set(group) <= outside.keys())
        assert host.clusters() == expected
        assert informative(tree) <= host.displays()
    return host


def example():
    tree = ("s", "top", ("d", "X", "A", "B", "B"), ("s", "Y", "B", "C", "C", "D"),
            ("s", "Z", ("d", "dd", "D", "D"), ("d", "ee", ("d", "ee0", "E", "E"), "E")))
    requested = informative(tree)
    assert not raw(tree).simple()
    fold = check_fold(tree)
    assert fold.costs() == (2, 2, 4, 12, 13, 2)

    def host(rows, costs, simple, displays):
        net = Network(edge_list({PLANT: ["top"], **rows}), "ABCDE")
        assert net.costs() == costs and net.reconciles(tree)
        assert net.simple() == simple and net.terminal() == simple
        assert (requested <= net.displays()) == displays
        if simple:
            check_opening(net)
        return net

    p = host({"top": ["x", "y"], "x": ["A", "B", "C", "hD"],
              "y": ["hD", "E"], "hD": ["D"]}, (1, 1, 3, 10, 10, 1), True, False)
    parallel = {"top": ["u", "u", "v"], "u": ["v"], "v": ["z"], "z": list("ABCDE")}
    q = host(parallel, (2, 2, 2, 10, 11, 2), False, False)
    w = host({"top": ["x", "y", "hA"], "x": ["hA", "B", "hC", "hD"],
              "y": ["hC", "hD", "E"], "hA": ["A"], "hC": ["C"], "hD": ["D"]},
             (3, 3, 3, 12, 14, 3), True, True)
    joins = {"h" + a: [a] for a in "ABCDE"}
    h = host({**parallel, **joins, "top": [*parallel["top"], *joins], "z": list(joins)},
             (7, 7, 2, 15, 21, 7), False, True)
    for frontier in ((p, q), (fold, w, h)):
        for x, y in combinations(frontier, 2):
            assert any(i < j for i, j in zip(x.costs(), y.costs()))
            assert any(i > j for i, j in zip(x.costs(), y.costs()))

    conflicts = ["ABC", "ABD", "BCD", "BDE", "CDE"]
    samples = {(frozenset("AB"), "E"), (frozenset("DE"), "A")}
    for a, b, c in conflicts:
        samples.add((frozenset([a, b]), c))
        samples.add((frozenset([b, c]), a))
        for pair in combinations((a, b, c), 2):
            closure = set(pair)
            while True:
                more = closure.union(*(set(t) for t in conflicts if len(closure & set(t)) >= 2))
                if more == closure:
                    break
                closure = more
            assert closure == fold.species
    assert samples <= requested
    assert {c for _, c in samples} == fold.species
    assert set().union(*(pair for pair, _ in samples)) == fold.species
    assert all(any((x in pair and y == c) or (y in pair and x == c) for pair, c in samples)
               for x, y in combinations(fold.species, 2))
    assert not any(all(sum(d[x] for x in req) == 1 for req in conflicts)
                   for d in (dict(zip("ABCDE", bits)) for bits in product([0, 1], repeat=5)))


def binary_copies():
    for k in range(13):
        extra = [f"D{i}" for i in range(k)]
        left = ("s", "left", ("s", "ab", "A", "B"), "C")
        right = ("s", "right", "A", ("s", "bc", "B", "C"))
        host = {"top": ["p", "q"], "p": ["A", "hB"], "q": ["hB", "C"], "hB": ["B"]}
        stem = "top"
        for a in reversed(extra):
            left = ("s", "l" + a, a, left)
            right = ("s", "r" + a, a, right)
            host["t" + a] = [a, stem]
            stem = "t" + a
        tree = ("d", "pair", left, right)
        species = [*"ABC", *extra]
        assert Counter(leaves(tree)) == {a: 2 for a in species}
        assert all(not set(leaves(l)) & set(leaves(r)) for t in (left, right)
                   for _, _, l, r in internal(t))
        folded = check_fold(tree, displays=k < 4)
        small = Network(edge_list({PLANT: [stem], **host}), species)
        assert folded.binary() and len(folded.hybrids) == len(species)
        assert len(folded.vertices) == 4 * len(species)
        assert small.binary() and small.simple() and small.terminal()
        assert len(small.hybrids) == 1 and small.reconciles(tree)
        assert informative(tree) <= small.displays()
        if k == 0:
            for a in species:
                candidate = Network(edge_list({PLANT: ["x"], "x": [a, "y"],
                                                "y": set(species) - {a}}), species)
                assert not candidate.reconciles(tree)


def combs():
    for s in range(2, 7):
        species = list("ABCDEF"[:s])
        for g in range(s, 2 * s + 4):
            for positive in [False, True]:
                if positive and g == s:
                    continue
                first = "s" if positive else "d"
                t = (first, "base", "A", "B")
                add = species[2:] if g == s else ["A", *species[2:], *species[1:], *(["A"] * g)]
                for i, a in enumerate(add[:g - 2]):
                    t = (first if i == 0 else "d", f"x{i}", t, a)
                assert len(leaves(t)) == g and not informative(t)
                m = min(s, g - s)
                folded = check_fold(t)
                assert folded.costs() == (m, g - s, g - 1, g + s + m, 2 * g - 1 + m, m)
                star = Network(edge_list({PLANT: ["t"], "t": species}), species)
                assert star.reconciles(t) != positive
                if positive:
                    low = Network(edge_list({PLANT: ["t"], "t": ["w", "hA"], "hA": ["A"],
                                             "w": ["hA", *species[1:]]}), species)
                    assert low.costs() == (1, 1, 2, s + 4, s + 4, 1) and low.reconciles(t)
                else:
                    assert star.costs() == (0, 0, 1, s + 2, s + 1, 0)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    example()
    binary_copies()
    combs()
    print("PASS folding, openings, reconciliation, switchings, conflicts and cost vectors")
