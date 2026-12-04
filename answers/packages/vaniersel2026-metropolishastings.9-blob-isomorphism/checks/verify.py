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
from blob_iso import Network, count_isomorphisms


def undirected(u, v):
    return u, v, False


def directed(u, v):
    return u, v, True


def relabel(data, rng, labels=True):
    vertices = sorted({v for u, w, _ in data["edges"] for v in (u, w)})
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


def main():
    rng = Random(89123)
    cases = [scaffold(i) for i in range(1, 5)] + [cyclic()]
    cases += [long_core(i, level) for i in range(0, 4) for level in range(2, 6)]
    checks, rejected = 0, 0
    for fixture in cases:
        first = Network(fixture)
        for _ in range(6):
            for same in (True, False):
                trial = Network(relabel(fixture, rng, labels=same))
                factors = count_isomorphisms(first, trial)
                exact = naive_count(first, trial)
                assert (prod(factors) if factors else 0) == exact
                assert exact > 0 or not same
                checks += 1
                rejected += exact == 0
    for count in (1, 2, 4, 20, 1800):
        fixture = scaffold(count)
        factors = count_isomorphisms(Network(fixture), Network(relabel(fixture, rng)))
        assert prod(factors) == 2**count
    fixture = long_core(12000, 5)
    assert prod(count_isomorphisms(Network(fixture), Network(relabel(fixture, rng)))) == 1
    recorded = json.loads((ROOT / "examples/four-blobs.json").read_text())
    assert recorded["leaves"] == scaffold(4)["leaves"]
    assert prod(count_isomorphisms(Network(recorded), Network(scaffold(4)))) == 16
    print(json.dumps({"whole_graph_comparisons": checks, "rejected_permutations": rejected,
                      "automorphism_product_blobs": 1800, "long_core_ports": 12000}, indent=2))


if __name__ == "__main__":
    main()
