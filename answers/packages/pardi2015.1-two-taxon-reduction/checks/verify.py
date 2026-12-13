"""Exact checks using only the original rooted weighted display semantics."""

from collections import defaultdict
from functools import cache
from itertools import combinations, product
from random import Random


class Network:
    def __init__(self, edges, taxa, root=0):
        self.edges = {edge: frozenset(lengths) for edge, lengths in edges.items()}
        self.taxa = tuple(taxa)
        self.root = root

    @cache
    def paths(self, v):
        if v == self.root:
            return ((),)
        return tuple(p + ((a, b, length),)
                     for (a, b), ls in self.edges.items() if b == v
                     for p in self.paths(a) for length in ls)

    def nelp(self):
        for x in self.taxa:
            lengths = [sum(a[2] for a in p) for p in self.paths(x)]
            if len(lengths) != len(set(lengths)):
                return False
        return True

    def displays(self):
        result = set()
        for paths in product(*(self.paths(x) for x in self.taxa)):
            edges = {arc for p in paths for arc in p}
            if len({v for _, v, _ in edges}) < len(edges):
                continue
            child_edges = defaultdict(list)
            for u, v, length in edges:
                child_edges[u].append((v, length))

            def tree(u):
                if u in self.taxa:
                    return ("leaf", u)
                children = [(length, tree(v)) for v, length in child_edges[u]]
                return ("node", tuple(sorted(children)))

            result.add(trim_tree(tree(self.root), set(self.taxa), root=True)[1])
        return result

    def restrict(self, taxa, reverse=False):
        retained = {(u, v) for x in taxa for p in self.paths(x) for u, v, _ in p}
        edges = {e: self.edges[e] for e in retained}
        while True:
            tails = defaultdict(list)
            for a, b in edges:
                tails[a].append(b)
            funnels = sorted(u for u, children in tails.items()
                             if u != self.root and len(children) == 1)
            if not funnels:
                return Network(edges, taxa, self.root)
            v = funnels[-1] if reverse else funnels[0]
            w, = tails[v]
            last = edges.pop((v, w))
            for u, t in list(edges):
                if t == v:
                    before = edges.pop((u, v))
                    merged = {l + r for l, r in product(before, last)}
                    edges[u, w] = edges.get((u, w), frozenset()) | merged


def trim_tree(tree, taxa, *, root=False):
    kind, data = tree
    if kind == "leaf":
        return (0, tree) if data in taxa else None
    children = []
    for length, subtree in data:
        selected = trim_tree(subtree, taxa)
        if selected is not None:
            shift, item = selected
            children.append((length + shift, item))
    if not children:
        return None
    if len(children) == 1 and not root:
        return children[0]
    return 0, ("node", tuple(sorted(children)))


def pair_triples(network):
    result = set()
    for tree in network.displays():
        _, branches = tree
        if len(branches) == 1:
            h, (_, branches) = branches[0]
        else:
            h = 0
        assert len(branches) == 2
        lengths = {leaf[1]: length for length, leaf in branches}
        x, y = network.taxa
        result.add((h, lengths[x], lengths[y]))
    return result


def rectangular(triples):
    return triples == set(product(*(set(d) for d in zip(*triples))))


def check_pairs(N, display_check=False):
    pair_results = []
    full = N.displays() if display_check else set()
    for taxa in combinations(N.taxa, 2):
        normal = N.restrict(taxa)
        reverse = N.restrict(taxa, reverse=True)
        assert normal.nelp() == reverse.nelp()
        assert normal.displays() == reverse.displays()
        if display_check:
            assert normal.displays() == {trim_tree(T, set(taxa), root=True)[1] for T in full}
        triples = pair_triples(normal)
        if rectangular(triples):
            assert len(set(p for p, _ in normal.edges)) <= 2
        pair_results.append(normal.nelp())
    assert N.nelp() == all(pair_results)


def fixtures():
    tree = Network({(0, 1): (1, 2), (1, 2): (1, 2), (1, 3): (1,), (0, 4): (1,)},
                   (2, 3, 4))
    assert rectangular(pair_triples(tree.restrict((2, 3))))
    assert not tree.restrict((2, 3)).nelp()
    assert tree.restrict((2, 4)).nelp()
    check_pairs(tree, display_check=True)

    geometry = Network({(0, 1): (1,), (0, 2): (1,), (1, 3): (1,), (1, 4): (1,),
                        (2, 3): (1,), (2, 5): (1,)}, (3, 4, 5))
    assert not geometry.restrict((3, 4)).nelp()
    check_pairs(geometry, display_check=True)

    closed = Network({(0, 1): (1, 2), (1, 2): (1,), (1, 3): (1,), (2, 3): (1,),
                      (2, 4): (1,)}, (3, 4))
    assert pair_triples(closed) == {(1, 1, 2), (2, 1, 1), (2, 1, 2), (3, 1, 1)}
    assert not rectangular(pair_triples(closed))
    assert not closed.nelp()
    check_pairs(closed, display_check=True)


def random_cases():
    rng = Random(20261203)
    for i in range(160):
        n = 5 + i % 3
        taxa = tuple(range(n - 3, n))
        edges = {(0, n - 3)}
        for u in range(1, n - 3):
            edges.add((rng.randrange(u), u))
            edges.update((u, v) for v in rng.sample(range(u + 1, n), 2))
        for x in taxa:
            edges.add((rng.randrange(n - 3), x))
        graph = Network({e: rng.sample((1, 2, 3, 4), rng.choice((1, 1, 2)))
                         for e in sorted(edges)}, taxa)
        check_pairs(graph, display_check=True)


if __name__ == "__main__":
    fixtures()
    random_cases()
    print("Checked three explicit examples and all pair restrictions of 160 exact weighted networks.")
