"""Cross-check blob counts against NetworkX VF2 on independent examples."""

from itertools import combinations, product
from random import Random

import networkx as nx

from automorphisms import count_automorphisms, mu_vectors, validate


def chain(blobs):
    graph = nx.DiGraph()
    tail = "root"
    labels = {}
    for i in range(blobs):
        top, left, right, p, q, side = ((i, x) for x in ("top", "left", "right", "p", "q", "leaf"))
        graph.add_edges_from([(tail, top), (top, left), (top, right)])
        graph.add_edges_from(product((left, right), (p, q)))
        graph.add_edge(p, side)
        labels[side] = i
        tail = q
    graph.add_edge(tail, "last")
    labels["last"] = blobs
    return graph, labels


def fence(t):
    """One level-t blob with t+1 embedded support trees (t at least two)."""
    graph = nx.DiGraph()
    parents = [("p", i) for i in range(t + 1)]
    graph.add_edge("root", ("tree", 0))
    for i in range(t):
        tree = ("tree", i)
        graph.add_edge(tree, parents[i])
        graph.add_edge(tree, ("tree", i + 1) if i + 1 < t else parents[t])
    labels = {}
    for i in range(t):
        ret, leaf = ("r", i), ("leaf", i)
        graph.add_edges_from([(parents[i], ret), (parents[i+1], ret), (ret, leaf)])
        labels[leaf] = i
    for j, p in enumerate([parents[0], parents[-1]], start=t):
        leaf = ("leaf", j)
        graph.add_edge(p, leaf)
        labels[leaf] = j
    return graph, labels


def batle_dihedral():
    graph = nx.DiGraph()
    graph.add_edges_from([("root", "p"), ("p", "x"), ("p", "z"), ("x", "a"), ("x", "b"),
                          ("z", "d"), ("z", "e"), ("s", "L"), ("t", "M")])
    graph.add_edges_from(product("ab", "ij"))
    graph.add_edges_from(product("de", "kl"))
    graph.add_edges_from([("i", "s"), ("k", "s"), ("j", "t"), ("l", "t")])
    return graph, {"L": "L", "M": "M"}


def random_network(rng, leaves, reticulations):
    graph = nx.DiGraph([(0, 1)])
    for i in range(2, 2 * leaves - 1, 2):
        old = rng.choice([v for v in graph if not graph[v]])
        graph.add_edges_from([(old, i), (old, i + 1)])
    for _ in range(reticulations):
        n = len(graph)
        edges = list(graph.edges())
        while True:
            (u, v), (x, y) = rng.sample(edges, 2)
            if y != u and not nx.has_path(graph, y, u):
                break
        graph.remove_edges_from([(u, v), (x, y)])
        graph.add_edges_from([(u, n), (n, v), (x, n + 1), (n + 1, y), (n, n + 1)])
    return graph, {v: v for v in graph if not graph[v]}


def vf2_count(graph, labels):
    tagged = graph.copy()
    nx.set_node_attributes(tagged, {v: (v in labels, labels.get(v)) for v in tagged}, "tag")
    matcher = nx.algorithms.isomorphism.DiGraphMatcher(
        tagged, tagged, node_match=lambda x, y: x["tag"] == y["tag"])
    return sum(1 for _ in matcher.isomorphisms_iter())


def orbit_stabilizer_mu(graph, labels):
    """Algorithm 3 of van Iersel et al., using whole-graph VF2 extension tests."""
    order = validate(graph, labels)
    mu = mu_vectors(graph, order)
    color = {v: (graph.in_degree(v), graph.out_degree(v), mu[v]) for v in order}
    fixed = set(order)
    positions = {v: i for i, v in enumerate(order)}
    freed = {}
    count = 1
    calls = 0
    for v in order:
        if v in labels:
            continue
        orbit = 1
        fixed.remove(v)
        for w in freed.get(color[v], []):
            calls += 1
            left = graph.copy()
            right = graph.copy()
            for side, special in ((left, v), (right, w)):
                for u in order:
                    marker = positions[u] if u in fixed else -2 if u == special else -1
                    side.nodes[u]["tag"] = (color[u], marker)
            matcher = nx.algorithms.isomorphism.DiGraphMatcher(
                left, right, node_match=lambda a, b: a["tag"] == b["tag"])
            orbit += int(matcher.is_isomorphic())
        freed.setdefault(color[v], []).append(v)
        count *= orbit
    return count, calls


def all_topologically_numbered(n):
    """Every valid network with all arcs increasing, each leaf fixed by its index."""
    degrees = [0] * n
    arcs = []

    def visit(i):
        if i == n:
            graph = nx.DiGraph()
            graph.add_nodes_from(range(n))
            graph.add_edges_from(arcs)
            yield graph, {v: v for v in graph if not graph[v]}
            return
        if i == 0:
            arities = (1,)
        elif degrees[i] == 1:
            arities = (0, 2)
        elif degrees[i] == 2:
            arities = (1,)
        else:
            return
        future = [v for v in range(i + 1, n) if degrees[v] < 2]
        for arity in arities:
            for children in combinations(future, arity):
                if i + 1 < n and degrees[i+1] == 0 and i + 1 not in children:
                    continue
                for v in children:
                    arcs.append((i, v))
                    degrees[v] += 1
                yield from visit(i + 1)
                for v in children:
                    degrees[v] -= 1
                    arcs.pop()
    yield from visit(0)


def brute_support(graph):
    pairs = [(v, tuple(graph.predecessors(v))) for v in graph if graph.in_degree(v) == 2]
    count = 0
    for mask in product((0, 1), repeat=len(pairs)):
        # The removed edges are distinguished by both endpoints.
        removed = {(pair[i], v) for i, (v, pair) in zip(mask, pairs)}
        count += all(not graph[u] or any((u, v) not in removed for v in graph[u]) for u in graph)
    return count


def run():
    from support import count_via_support, odd_support_count
    census = 0
    for n in (2, 4, 6, 8):
        for graph, labels in all_topologically_numbered(n):
            ref = vf2_count(graph, labels)
            assert count_automorphisms(graph, labels)[0] == ref
            supports, via_support = count_via_support(graph, labels)
            assert supports == brute_support(graph)
            assert via_support == (ref if supports else None)
            census += 1
    print(f"Exhausted {census} topologically numbered networks through eight vertices.")
    rng = Random(251)
    for b in range(1, 7):
        graph, labels = chain(b)
        for with_mu in (False, True):
            count, blobs = count_automorphisms(graph, labels, with_mu=with_mu)
            assert count == 2**b
            assert [s.tied_pairs for s in blobs] == [2] * b
        assert count_via_support(graph, labels) == (2**b, count)
        assert vf2_count(graph, labels) == count
        assert orbit_stabilizer_mu(graph, labels)[0] == count
    for t in range(2, 11):
        graph, labels = fence(t)
        assert count_via_support(graph, labels) == (t+1, 1)
        assert vf2_count(graph, labels) == 1
        ordinary, stats = count_automorphisms(graph, labels)
        assert ordinary == 1 and [s.tied_pairs for s in stats] == [t-2]
        assert count_automorphisms(graph, labels, with_mu=True)[1][0].tied_pairs == 0
    graph, labels = batle_dihedral()
    assert vf2_count(graph, labels) == 8
    assert all(count_automorphisms(graph, labels, with_mu=m)[0] == 8 for m in (False, True))
    strict = 0
    for _ in range(160):
        graph, labels = random_network(rng, rng.randint(2, 5), rng.randint(0, 5))
        ref = vf2_count(graph, labels)
        supports, support_order = count_via_support(graph, labels)
        assert supports == brute_support(graph)
        assert odd_support_count(graph) == bool(supports % 2)
        assert support_order == (ref if supports else None)
        ordinary, blobs = count_automorphisms(graph, labels)
        refined, mu_blobs = count_automorphisms(graph, labels, with_mu=True)
        assert ordinary == refined == ref
        x = sum(b.orders_tested for b in blobs)
        y = sum(b.orders_tested for b in mu_blobs)
        assert y <= x
        strict += int(y < x)
        # Renumber and reinsert vertices to change both the initial orders and the anchor order.
        vs = list(graph)
        rng.shuffle(vs)
        relabel = dict(zip(vs, range(len(vs))))
        renamed = nx.DiGraph()
        renamed.add_nodes_from(relabel[v] for v in vs)
        renamed.add_edges_from((relabel[u], relabel[v]) for u, v in reversed(list(graph.edges())))
        assert count_automorphisms(renamed, {relabel[v]: a for v, a in labels.items()})[0] == ref
    assert strict > 0
    print(f"VF2 agrees on 160 seeded random networks, six chains, nine single-blob fences and the dihedral example.")
    print(f"Path counts reduced the number of local orders on {strict} of the 160 random networks.")


if __name__ == "__main__":
    run()
