"""Independently compare whole mixed-graph permutations on small cases."""

from collections import Counter
from itertools import permutations, product
from math import prod
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from blob_iso import (
    Network, bridge_ids, count_isomorphisms, decompose,
    exact_product, freeze, graph_type, paint, schedule,
)
from checks.networks import exchange_layers, random_network, repeated_source
from checks.uncoloured import plain_count


def undirected(u, v):
    return u, v, False


def directed(u, v):
    return u, v, True


def relabel(data, rng, labels=True):
    vertices = sorted({v for u, w, _ in data["edges"] for v in (u, w)} | set(data["leaves"].values()))
    mapping = {v: 100 + w for v, w in zip(vertices, rng.sample(vertices, len(vertices)), strict=True)}
    rows = []
    for u, v, d in data["edges"]:
        if not d and rng.randrange(2):
            u, v = v, u
        rows.append((mapping[u], mapping[v], d))
    rng.shuffle(rows)
    leaves = sorted(data["leaves"].items())
    if not labels:
        names = [name for name, _ in leaves]
        rng.shuffle(names)
        leaves = tuple((x, v) for x, (_, v) in zip(names, leaves, strict=True))
    return {"edges": rows, "leaves": {name: mapping[v] for name, v in leaves}}


def naive_count(first, second):
    graphs = [first, second]
    colors = tuple({v: graph.labels.get(v, "") for v in graph.incident} for graph in graphs)
    while True:
        profiles = tuple({v: (colors[i][v], tuple(sorted((direction, colors[i][w])
                                                       for _, w, direction in row)))
                          for v, row in graph.incident.items()} for i, graph in enumerate(graphs))
        unique = sorted(set(profiles[0].values()) | set(profiles[1].values()))
        ids = {profile: i for i, profile in enumerate(unique)}
        new = tuple({v: ids[value] for v, value in row.items()} for row in profiles)
        if Counter(new[0].values()) != Counter(new[1].values()):
            return 0
        if new == colors:
            break
        colors = new

    def key(edges):
        return Counter((a, b, d) if d or a <= b else (b, a, d) for a, b, d in edges)

    bins = [[sorted(v for v in row if row[v] == c) for c in sorted(set(row.values()))]
            for row in colors]
    start = [x for b in bins[0] for x in b]
    target = key(second.edges)
    valid = 0
    for choice in product(*(permutations(b) for b in bins[1])):
        mapping = dict(zip(start, (x for b in choice for x in b), strict=True))
        valid += key((mapping[a], mapping[b], d) for a, b, d in first.edges) == target
    return valid


def scaffold(count):
    # A binary caterpillar with one spare labelled leaf at each end.
    edges, leaves = [], {}
    for i in range(count):
        if i:
            edges.append(undirected(i - 1, i))
    if count == 1:
        # Two outer branches and the central blob port.
        leaves["outer0"], leaves["outer1"] = 1, 2
        edges.extend((undirected(0, 1), undirected(0, 2)))
    else:
        leaves["outer0"], leaves["outer1"] = count, count + 1
        edges.extend((undirected(0, count), undirected(count - 1, count + 1)))
    fresh = count + 2
    for i in range(count):
        p, q, s, u, v, x, y = range(fresh, fresh + 7)
        fresh += 7
        edges.extend((undirected(i, s), undirected(p, s), undirected(s, q),
                      directed(p, u), directed(q, u), directed(p, v), directed(q, v),
                      undirected(u, x), undirected(v, y)))
        leaves[f"a{i}"] = x
        leaves[f"b{i}"] = y
    return {"edges": edges, "leaves": leaves}


def cyclic():
    return {"edges": [directed(0, 0), undirected(0, 2), undirected(2, 1), undirected(2, 3),
                      directed(3, 4), directed(3, 4), undirected(4, 7), undirected(7, 5), undirected(7, 6)],
            "leaves": {"a": 1, "b": 5, "c": 6}}


def long_core(taxa, retics):
    width = 2 * retics - 2
    edges = [undirected(i, i + 1) for i in range(width - 1)]
    leaves = {}
    for i, tail in enumerate((0, *range(retics - 1))):
        v, label = width + 2 * i, width + 2 * i + 1
        edges.extend((directed(tail, v), directed(width - tail - 1, v), undirected(v, label)))
        leaves[f"retic{i}"] = label
    strand = [0, *range(width + 2 * retics, width + 2 * retics + 2 * taxa, 2), 1]
    edges.remove(undirected(0, 1))
    edges.extend(undirected(a, b) for a, b in zip(strand, strand[1:]))
    for i, v in enumerate(strand[1:-1]):
        edges.append(undirected(v, v + 1))
        leaves[f"top{i}"] = v + 1
    return {"edges": edges, "leaves": leaves}


def brute_bridges(graph):
    result = set()
    for j, (u, v, _) in enumerate(graph.edges):
        seen, todo = {u}, [u]
        for x in todo:
            for edge, y, _ in graph.incident[x]:
                if edge != j and y not in seen:
                    seen.add(y)
                    todo.append(y)
        if v not in seen:
            result.add(j)
    return result


def check_shape(network):
    assert bridge_ids(network) == brute_bridges(network)
    _, blobs = decompose(network)
    for graph, marks in blobs:
        core = freeze(graph, marks)
        rank = sum(map(len, graph.values())) // 2 + 1 - len(graph)
        if len(graph) > 1:
            assert len(core.rows) == 2 * (rank - 1)
        colours, edges = paint(core, {})
        assert len(colours) <= 8 * max(0, rank - 1)
        assert len(set(frozenset(e) for e in edges)) == len(edges)
        assert all(a != b for a, b in edges)
        assert max(Counter(v for e in edges for v in e).values(), default=0) <= 3
        plan = schedule(core)
        assert sum(len(s) == 2 for _, _, s in plan) <= max(0, rank - 1)


def plain_whole(first, second):
    tree, left = decompose(first)
    other, right = decompose(second)
    if tree != other:
        return 0
    return prod(plain_count(freeze(*x), freeze(*y)) for x, y in zip(left, right, strict=True))


def compare(first, second, expected=None, *, plain=False):
    actual = naive_count(first, second)
    if expected is not None:
        assert actual == expected
    for method in (("python", "pairs", "bliss", "auto") if graph_type() else ("python", "pairs", "auto")):
        factors = count_isomorphisms(first, second, method)
        assert exact_product(factors) == actual
        assert all(x > 0 and (x & (x - 1)) == 0 for x in factors)
        assert bool(count_isomorphisms(second, first, method, decision=True)) == bool(actual)
    if plain and graph_type():
        assert plain_whole(first, second) == actual
    return actual


def main():
    rng = Random(89123)
    cases = [scaffold(i) for i in range(1, 5)] + [cyclic()]
    cases += [long_core(i, level) for i in range(4) for level in range(2, 6)]
    cases += [exchange_layers(i) for i in range(1, 6)]
    cases += [repeated_source(i) for i in (1, 5)]
    cases += [{"edges": [], "leaves": {"single": 0}}]
    checks, rejected = 0, 0
    for fixture in cases:
        first = Network(fixture)
        check_shape(first)
        for i in range(6):
            for same in (True, False):
                trial = Network(relabel(fixture, rng, labels=same))
                result = compare(first, trial, plain=i == 0)
                assert result > 0 or not same
                checks += 1
                rejected += result == 0
    for n, r in product(range(1, 7), range(7)):
        if n + r < 2:
            continue
        for i in range(8):
            data = random_network(n, r, rng, interleave=bool(i % 2))
            first = Network(data)
            check_shape(first)
            copy = Network(relabel(data, rng))
            second = Network(random_network(n, r, rng, interleave=bool(i % 2)))
            assert compare(first, copy, plain=i == 0) > 0
            rejected += compare(first, second, plain=i == 0) == 0
            checks += 2

    # Fixed entries and dart orientations are separate rejection conditions.
    left = Network(cyclic())
    changed = cyclic()
    changed["edges"][0] = undirected(0, 0)
    compare(left, Network(changed), 0, plain=True)
    changed = cyclic()
    changed["edges"][5] = directed(4, 3)
    compare(left, Network(changed), 0, plain=True)
    mixed = exchange_layers(3)
    changed = exchange_layers(3)
    changed["edges"][4] = directed(3, 1)
    compare(Network(mixed), Network(changed), 0, plain=True)
    for count in (1, 2, 4, 20, 1800):
        data = scaffold(count)
        factors = count_isomorphisms(Network(data), Network(relabel(data, rng)))
        assert exact_product(factors) == 2**count
    data = long_core(12000, 5)
    assert exact_product(count_isomorphisms(Network(data), Network(relabel(data, rng)))) == 1
    data = repeated_source(2200)
    assert exact_product(count_isomorphisms(Network(data), Network(relabel(data, rng)))) == 1
    recorded = json.loads((ROOT / "examples/four-blobs.json").read_text())
    assert recorded["leaves"] == scaffold(4)["leaves"]
    assert exact_product(count_isomorphisms(Network(recorded), Network(scaffold(4)))) == 16

    if graph_type():
        choice = exchange_layers(128)
        a, b = Network(choice), Network(relabel(choice, rng))
        assert count_isomorphisms(a, b, "bliss") == [2**128]
        print("BLISS and plain expansions checked.", file=sys.stderr)
    else:
        print("Install igraph for BLISS and plain expansion checks.", file=sys.stderr)
    print(json.dumps({"whole_graph_comparisons": checks + 3, "rejected_permutations": rejected + 3,
                      "automorphism_product_blobs": 1800, "long_core_ports": 12000,
                      "repeated_source_digons": 2200}, indent=2))


if __name__ == "__main__":
    main()
