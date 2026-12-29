"""Induced restrictions and the visibility of unlabelled attachments."""

from itertools import combinations, permutations

from quarnets import Graph, isomorphic


def kernel(cherries=False):
    graph = Graph()
    center, a, b, c = (graph.new() for _ in range(4))
    for v in (a, b, c):
        graph.join(v, center)
    for i, (v, w) in enumerate([(a, b), (b, c), (c, a)]):
        x, y = graph.new(), graph.new()
        graph.join(v, x)
        graph.join(x, y)
        graph.join(y, w)
        for label, node in [(2*i, x), (2*i+1, y)]:
            if cherries and label < 2:
                other = graph.new()
                graph.join(node, other)
                node = other
                graph.mark(node, label+6)
            graph.mark(node, label)
    graph.binary()
    return graph


def induced(g, keep):
    h = g.restrict(keep)
    while True:
        bridges = []
        for x, y in h.edges():
            h.split(x, y)
            if y not in h.reach(x):
                bridges.append((x, y))
            h.join(x, y)
        for x, y in bridges:
            h.split(x, y)
        blocks = {frozenset(h.reach(x)) for x in h.adj}
        for x, y in bridges:
            h.join(x, y)
        for block in blocks:
            exits = [v for x in block for v in h.adj[x] if v not in block]
            if len(exits) == 2 and len(block) > 1:
                for x in block:
                    h.remove(x)
                h.join(*exits)
                break
        else:
            h.binary()
            return h


def deletion_orders():
    graph = kernel(cherries=True)
    collapsed = False
    for keep in combinations(graph.leaves, 4):
        direct = graph.restrict(keep)
        card = induced(graph, keep)
        collapsed |= len(card.adj) < len(direct.adj)
        for order in permutations(graph.leaves.keys() - set(keep)):
            h = graph
            for x in order:
                h = induced(h, h.leaves.keys() - {x})
            assert isomorphic(h, card)
    assert collapsed


def pendant(graph, a, b):
    z = graph.new()
    graph.split(a, b)
    graph.join(a, z)
    graph.join(z, b)
    ports = [graph.new() for _ in range(4)]
    for x, y in combinations(ports, 2):
        graph.join(x, y)
    p = graph.new()
    graph.split(*ports[:2])
    for v in [z, *ports[:2]]:
        graph.join(p, v)


def hidden_branch():
    g = kernel()
    for a, b in g.edges():
        h = g.copy()
        pendant(h, a, b)
        assert isomorphic(h.restrict(h.leaves), g)
        for keep in combinations(g.leaves, 4):
            if any(v in (a, b) and i not in keep for i, v in g.leaves.items()):
                continue
            card = h.copy()
            for i in h.leaves.keys() - set(keep):
                card.remove(card.leaves.pop(i))
            card.squeeze()
            reduced = g.restrict(keep)
            assert isomorphic(card.restrict(keep), reduced)
            assert len(card.adj) > len(reduced.adj)
            assert card.reach(a if a in card.adj else card.leaves[keep[0]]) == card.adj.keys()
            assert all(len(ns) == (1 if x in card.leaves.values() else 3)
                       for x, ns in card.adj.items())
            break
        else:
            raise AssertionError("No witness for the chosen attachment")


def run():
    deletion_orders()
    hidden_branch()
    print("PASS recursive induced cards and hidden attachment witnesses")


if __name__ == "__main__":
    run()
