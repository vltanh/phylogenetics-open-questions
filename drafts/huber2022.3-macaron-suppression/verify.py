"""Check the normalizer against genuine unweighted graphs with serial diamonds."""

import importlib.util
import itertools
import random
from pathlib import Path

import networkx as nx

from normalize import normalize, reconstruct_compressed

directory = Path(__file__).resolve().parents[1] / "huber2022.1-level-two-distance-reconstruction"
spec = importlib.util.spec_from_file_location("level_two_oracles", directory / "verify.py")
oracles = importlib.util.module_from_spec(spec)
spec.loader.exec_module(oracles)


def matrix(graph, n):
    return [[lengths[i] for i in range(n)] for x in range(n)
            for lengths in [nx.single_source_shortest_path_length(graph, x)]]


def decorate(core, n, counts):
    graph = core.copy()
    original = list(nx.bridges(core))
    assert len(original) == len(counts)
    labels = frozenset(range(n))
    splits = {}
    for i, ((u, v), t) in enumerate(zip(original, counts)):
        core.remove_edge(u, v)
        shore = labels.intersection(nx.node_connected_component(core, u))
        core.add_edge(u, v)
        if 0 in shore:
            shore = labels - shore
        assert shore not in splits
        splits[shore] = t
        graph.remove_edge(u, v)
        previous = u
        for j in range(t):
            a, b, c, d = [("macaron", i, j, k) for k in range(4)]
            graph.add_edges_from([(previous, a), (a, b), (a, c), (b, c), (b, d), (c, d)])
            previous = d
        graph.add_edge(previous, v)
    return graph, splits


def check(core, n, counts):
    graph, expected = decorate(core, n, counts)
    reduced, decoded = normalize(matrix(graph, n))
    assert decoded == expected, (n, decoded, expected)
    assert reduced == matrix(core, n)


def main():
    randomizer = random.Random(298)
    tested = 0
    for t in range(10):
        check(nx.path_graph(2), 2, [t])
        tested += 1
    for n in range(3, 7):
        star = nx.Graph((i, n) for i in range(n))
        for chart in oracles.charts(range(n)):
            core = oracles.literal(star, {n: chart}, n)
            markings = itertools.product(range(3), repeat=n) if n <= 4 else [
                [randomizer.randrange(5) for _ in range(n)]]
            for counts in markings:
                check(core, n, counts)
                tested += 1
    for a, b in itertools.combinations((1, 2, 3), 2):
        other, = {1, 2, 3} - {a, b}
        skeleton = nx.Graph([(4, 0), (4, other), (4, 5), (5, a), (5, b)])
        for p, q in itertools.product(oracles.charts(skeleton[4]), oracles.charts(skeleton[5])):
            core = oracles.literal(skeleton, {4: p, 5: q}, 4)
            for counts in itertools.product(range(2), repeat=5):
                check(core, 4, counts)
                tested += 1
    # Higher-valence nodes, multiple junctions and many duplicate splits.
    for n in range(5, 15):
        for trial in range(10):
            skeleton = nx.Graph()
            skeleton.add_edge(0, n)
            next_node = n + 1
            queue = [(n, list(range(1, n)))]
            while queue:
                u, group = queue.pop()
                randomizer.shuffle(group)
                count = randomizer.randrange(2, min(len(group), 5) + 1)
                cuts = [0, *sorted(randomizer.sample(range(1, len(group)), count - 1)), len(group)]
                for i, j in zip(cuts, cuts[1:]):
                    if j == i + 1:
                        skeleton.add_edge(u, group[i])
                    else:
                        skeleton.add_edge(u, next_node)
                        queue.append((next_node, group[i:j]))
                        next_node += 1
            charts = {v: randomizer.choice(list(oracles.charts(skeleton[v])))
                      for v in skeleton if v >= n}
            check(oracles.literal(skeleton, charts, n), n,
                  [randomizer.randrange(6) for _ in skeleton.edges])
            tested += 1
    large = 10**100 + 1
    assert normalize([[0, 1+3*large], [1+3*large, 0]])[1] == {frozenset({1}): large}
    compressed_cases = 0
    for chart in oracles.charts(range(3)):
        skeleton = nx.Graph((x, 3) for x in range(3))
        core = oracles.literal(skeleton, {3: chart}, 3)
        expanded, expected = decorate(core, 3, [1, 0, 2])
        low, high = oracles.oracle(expanded, 3)
        answer, counts = reconstruct_compressed(low, high)
        vertices = nx.Graph(answer)
        nx.set_node_attributes(vertices, {x: x for x in range(3)}, "taxon")
        match = nx.algorithms.isomorphism.categorical_node_match("taxon", None)
        assert counts == expected and nx.is_isomorphic(vertices, core, node_match=match)
        compressed_cases += 1
    print(f"Verified compressed extremal reconstruction on {compressed_cases} three-taxon cores.")
    print(f"Recovered every split count and suppressed matrix on {tested} literal networks.")
    print("The compressed two-taxon check recovers a 101-digit number of diamonds.")


if __name__ == "__main__":
    main()
