"""Check by inspecting raw arc subsets, without using switchings as the oracle."""
from itertools import combinations
from random import Random

import networkx as nx

from cover import local_masks, minimum_cover, pieces, positive_count


def is_embedding(g, arcs):
    root = next(v for v, d in g.in_degree if not d)
    leaves = {v for v, d in g.out_degree if not d}
    sub = nx.DiGraph()
    sub.add_node(root)
    sub.add_edges_from(arcs)
    return (nx.is_arborescence(sub)
            and {v for v, d in sub.out_degree if not d} == leaves)


def oracle(g):
    arcs = list(g.edges)
    valid = []
    for n in range(len(arcs) + 1):
        for chosen in combinations(arcs, n):
            if is_embedding(g, chosen):
                valid.append(frozenset(chosen))
    targets = frozenset(arcs)
    unions = {frozenset()}
    for k in range(1, len(valid) + 1):
        unions = {s | u for s in unions for u in valid}
        if targets in unions:
            return k
    raise AssertionError("no cover")


def network(seed, steps):
    """Add a leaf or a forward link between distinct subdivided arcs."""
    rng = Random(seed)
    g = nx.DiGraph([(0, 1), (0, 2)])
    for _ in range(steps):
        a, b = len(g), len(g) + 1
        if rng.randrange(3) == 0:
            parent = rng.choice([v for v, d in g.out_degree if d == 0])
            g.add_edges_from([(parent, a), (parent, b)])
            continue
        e, f = rng.sample(list(g.edges), 2)
        if nx.has_path(g, f[1], e[0]):
            e, f = f, e
        g.remove_edges_from([e, f])
        g.add_edges_from([(e[0], a), (a, e[1]), (f[0], b), (b, f[1]), (a, b)])
    return g


def fan(m):
    """r=m-1 reticulations coalescing below m feeder vertices with private leaves."""
    g = nx.DiGraph()
    current = "root"
    for i in range(m - 1):
        right = f"s{i}" if i < m-2 else f"f{i+1}"
        g.add_edges_from([(current, f"f{i}"), (current, right)])
        current = right
    for i in range(m):
        g.add_edge(f"f{i}", f"x{i}")
    left = "f0"
    for i in range(1, m):
        g.add_edges_from([(left, f"r{i}"), (f"f{i}", f"r{i}")])
        left = f"r{i}"
    g.add_edge(left, "y")
    return g


def one_terminal_layers(layers):
    g = nx.DiGraph([(0, 1), (0, 2)])
    front = [1, 2]
    for j in range(layers):
        retics = [3+4*j, 4+4*j]
        g.add_edges_from((u, v) for u in front for v in retics)
        if j + 1 == layers:
            last = 5+4*j
            g.add_edges_from((u, last) for u in retics)
            g.add_edge(last, last+1)
        else:
            front = [5+4*j, 6+4*j]
            g.add_edges_from(zip(retics, front))
    return g


def check(g, exhaustive=False):
    result = minimum_cover(g)
    assert all(is_embedding(g, x) for x in result)
    assert set.union(*result) == set(g.edges)
    if exhaustive:
        assert len(result) == oracle(g)
    _, bs = pieces(g)
    counts = []
    for block, marks in bs:
        masks, target = local_masks(block, marks)
        r = target.bit_length() // 2
        counts.append(next(k for k in range(1, r + 2)
                           if positive_count(masks, target, k) > 0))
    assert len(result) == max(counts)
    return len(result)


if __name__ == "__main__":
    trivial = nx.DiGraph()
    trivial.add_node("one")
    assert check(trivial, True) == 1
    # Original Figure 2(i) and (ii), author PDF p. 6.
    ladder = nx.DiGraph([("rho","t1"), ("rho","right"), ("right","x3"),
                         ("right","r1"), ("t4","x1"), ("r4","x2")])
    for i in range(1,5):
        ladder.add_edge(f"t{i}", f"r{i}")
        if i < 4:
            ladder.add_edge(f"t{i}", f"t{i+1}")
            ladder.add_edge(f"r{i}", f"r{i+1}")
    crossed = nx.DiGraph([("rho","left"), ("rho","split"), ("split","middle"),
                          ("split","right"), ("left","x1"), ("left","r1"),
                          ("middle","r1"), ("middle","r2"), ("right","r2"),
                          ("right","x3"), ("r1","sink"), ("r2","sink"), ("sink","x2")])
    assert check(ladder) == 5 and check(crossed, True) == 4
    print("Recovered both original Figure 2 optima (5 and 4).")
    for seed in range(50):
        check(network(seed, 2), True)
    for seed in range(80):
        check(network(seed, 5))
    for m in range(2, 8):
        assert check(fan(m)) == m
    assert check(one_terminal_layers(1), True) == 4
    for j in (2, 3):
        assert check(one_terminal_layers(j)) == 4
    large = one_terminal_layers(60)
    witness = minimum_cover(large)
    assert len(witness) == 4 and all(is_embedding(large, s) for s in witness)
    assert set.union(*witness) == set(large.edges)
    print("Passed matching on 1, 2, 3 and 60 layers, including a level-121 blob.")
    print("Passed singleton, 50 raw-subset comparisons, 80 larger networks,"
          " and six sharp level+1 families; all witnesses and counts checked.")
