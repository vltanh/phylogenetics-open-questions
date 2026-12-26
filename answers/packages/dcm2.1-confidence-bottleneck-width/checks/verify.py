"""Verify the short-quartet, backbone, and interval claims on small cases."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
import json
from math import comb, prod
from pathlib import Path
from random import Random

from certificate import confidence_threshold, outer_interval


def adjacency(edges, weights):
    result = defaultdict(dict)
    for (a, b), weight in zip(edges, weights, strict=True):
        result[a][b] = result[b][a] = weight
    return result


def walk(tree, root, parent, distance=0, path=()):
    path = path + (root,)
    yield root, distance, path
    for vertex, weight in tree[root].items():
        if vertex != parent:
            yield from walk(tree, vertex, root, distance + weight, path)


def arm(tree, root, parent):
    return {vertex: distance for vertex, distance, _ in walk(tree, root, parent)
            if vertex >= 0}


def short_quartets(tree):
    for u in tree:
        for v in tree[u]:
            if not u < v < 0:
                continue
            branches = [arm(tree, z, u) for z in tree[u] if z != v]
            branches += [arm(tree, z, v) for z in tree[v] if z != u]
            nearest = [[x for x in branch if branch[x] == min(branch.values())] for branch in branches]
            yield from product(*nearest)


def components(vertices, edges):
    unexplored = set(vertices)
    nbs = defaultdict(set)
    for a, b in edges:
        nbs[a].add(b)
        nbs[b].add(a)
    while unexplored:
        first = unexplored.pop()
        seen, stack = {first}, [first]
        while stack:
            current = stack.pop()
            new = nbs[current] & unexplored
            unexplored -= new
            seen |= new
            stack.extend(new)
        yield seen


def pairs(vertices):
    return set(combinations(sorted(vertices), 2))


def edges_at(distance, threshold):
    return {pair for pair, length in distance.items() if length <= threshold}


def topology_edges(n):
    if n == 3:
        yield ((0, -1), (1, -1), (2, -1))
        return
    for old in topology_edges(n - 1):
        for i, (a, b) in enumerate(old):
            new = -(n - 2)
            yield old[:i] + old[i + 1:] + ((a, new), (b, new), (n - 1, new))


def backbone_pieces(tree, shared):
    root = min(shared)
    paths = {node: path for node, _, path in walk(tree, root, None)}
    core = defaultdict(set)
    for leaf in shared:
        for a, b in zip(paths[leaf], paths[leaf][1:]):
            core[a].add(b)
            core[b].add(a)
    endpoints = {vertex for vertex in core if len(core[vertex]) != 2}
    for start in endpoints:
        for vertex in core[start]:
            previous, attachment = start, set()
            while vertex not in endpoints:
                for neighbor in tree[vertex]:
                    if neighbor not in core[vertex]:
                        attachment.update(arm(tree, neighbor, vertex))
                previous, vertex = vertex, next(next_node for next_node in core[vertex]
                                                 if next_node != previous)
            if start < vertex and attachment:
                yield attachment


def check_tree(tree, n, check_separators):
    taxa = set(range(n))
    distance = {(i, j): v for i in range(n) for j, v, _ in walk(tree, i, None)
                if j > i}
    quartets = list(short_quartets(tree))
    width = max(distance[pair] for quartet in quartets for pair in pairs(quartet))
    r = next(t for t in sorted(set(distance.values()))
             if len(list(components(taxa, edges_at(distance, t)))) == 1)
    graph = edges_at(distance, r)
    assert r <= width <= 3 * r
    for quartet in quartets:
        assert len(list(components(quartet, graph & pairs(quartet)))) == 1
    validated = 0
    if check_separators:
        short_graph = set.union(*(pairs(q) for q in quartets))
        # Include the short graph itself and several supergraphs.
        for more in (short_graph, edges_at(distance, width), edges_at(distance, 3 * r)):
            for size in range(n):
                for x in combinations(range(n), size):
                    if not pairs(x) <= more:
                        continue
                    groups = list(components(taxa - set(x), more))
                    if len(groups) < 2:
                        continue
                    assert size >= 2
                    for piece in backbone_pieces(tree, x):
                        assert sum(bool(piece & a) for a in groups) == 1
                    validated += 1
    return validated


def comb_tree(n):
    edges = [(-1, 0), (-1, 1)]
    for i in range(1, n - 2):
        edges.extend(((-i, -i - 1), (-i - 1, i + 1)))
    return tuple(edges + [(-(n - 2), n - 1)])


def model_alignment(graph, number, sites, seed):
    rng = Random(seed)
    words = [[] for _ in range(number)]

    def evolve(taxon, parent, label):
        if taxon >= 0:
            words[taxon].append(label)
        for child, fidelity in graph[taxon].items():
            if child == parent:
                continue
            state = label if rng.randrange(fidelity.denominator) < fidelity.numerator else rng.choice("ACGT")
            evolve(child, taxon, state)

    for _ in range(sites):
        evolve(-1, None, rng.choice("ACGT"))
    return ["".join(word) for word in words]


def run_checks():
    validated = {"weighted_quartet_trees": 0, "larger_weighted_trees": 0,
                 "clique_separator_checks": 0, "binomial_coverages": 0}
    rng = Random(123)
    for edges in topology_edges(4):
        for weights in product(range(1, 4), repeat=len(edges)):
            validated["clique_separator_checks"] += check_tree(adjacency(edges, weights), 4, True)
            validated["weighted_quartet_trees"] += 1
    for n in (5, 6, 7):
        for edges in list(topology_edges(n))[:120]:
            weights = [rng.choice([1, 1, 2, 3, 5, 12]) for _ in edges]
            validated["clique_separator_checks"] += check_tree(adjacency(edges, weights), n, True)
            validated["larger_weighted_trees"] += 1

    e = Fraction(1, 100)
    # Explicitly force the A-B-D-C path on the quartet for the sharpness check.
    adversary = adjacency(((0, -1), (1, -1), (-1, -2), (-2, 2), (-2, 3)),
                          (1 - e, e, 1 - 2 * e, e, 1 - e))
    assert dict(arm(adversary, 0, None))[3] == 3 - 4 * e
    matrix = {(i, j): dist for i in range(4) for j, dist, _ in walk(adversary, i, None)
              if j > i}
    assert len(list(components(range(4), edges_at(matrix, 1)))) == 1
    assert len(list(components(range(4), edges_at(matrix, 1 - e)))) > 1

    gamma = Fraction(1, 40)
    for sites in range(1, 9):
        limits = [outer_interval(sites, k, gamma, 12) for k in range(sites + 1)]
        for numerator in range(16):
            p = Fraction(numerator, 20)
            coverage = sum(comb(sites, k) * p**k * (1-p)**(sites-k)
                           for k, (lo, hi) in enumerate(limits) if lo <= p <= hi)
            assert coverage >= 1 - 2 * gamma
            validated["binomial_coverages"] += 1

    n = 12
    edges = comb_tree(n)
    likelihood_tree = adjacency(edges, [Fraction(3, 4) if max(edge) < 0 else Fraction(15, 16)
                                        for edge in edges])
    alignment = model_alignment(likelihood_tree, n, 600, 329)
    threshold = confidence_threshold(alignment, Fraction(1, 20), 12)
    assert 0 < threshold.upper_width_fidelity <= threshold.lower_width_fidelity
    assert threshold.saturated_pairs > 0
    # All pendant lengths agree, so the number of internal edges decides
    # every closest-leaf comparison in each arm.
    short_graph = set.union(*(pairs(q) for q in short_quartets(
        adjacency(edges, [2 if max(edge) < 0 else 1 for edge in edges]))))
    path_fidelity = {
        (i, j): prod(likelihood_tree[u][v] for u, v in zip(path, path[1:]))
        for i in range(n) for j, _, path in walk(likelihood_tree, i, None) if j > i
    }
    width_fidelity = min(path_fidelity[edge] for edge in short_graph)
    assert threshold.upper_width_fidelity <= width_fidelity <= threshold.lower_width_fidelity
    assert short_graph <= threshold.edges < pairs(range(n))
    validated["saturated_pairs_with_finite_threshold"] = threshold.saturated_pairs
    validated["confidence_graph_edges"] = len(threshold.edges)

    inconclusive = confidence_threshold([c * 16 for c in "ACGT"])
    assert inconclusive.upper_width_fidelity == 0
    assert inconclusive.edges == pairs(range(4))
    return validated


if __name__ == "__main__":
    result = run_checks()
    print(json.dumps(result, indent=2))
    expected = Path(__file__).with_name("results.json")
    assert result == json.loads(expected.read_text())
