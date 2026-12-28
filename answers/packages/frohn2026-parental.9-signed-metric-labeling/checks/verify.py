"""Independent checks of reduced energies, graph cuts and reconstructed lineages."""

from itertools import combinations, product
from math import isclose
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from instances import Network, alternating_spine, normal_spines
from native_models import pps
from signed_labeling import (Energy, binary_energy, binary_lineages, decompose, minimum_deletion,
                             pair_tables, solve_binary, switching)
from uniform import ternary_cover
from uniform_models import check_uniform


def match_spine(matching, descendants, terminal=0):
    graph = Network([None], [])
    spine = [graph.root]
    for _ in range(2*len(matching)-1):
        spine.append(graph.add(spine[-1]))
    graph.add(spine[-1], label=terminal)
    for (a, b), observed in zip(matching, descendants, strict=True):
        h = graph.add(spine[a], spine[b])
        if len(observed) == 1:
            graph.add(h, label=observed[0])
        else:
            tip = graph.add(h)
            for state in observed[:-2]:
                graph.add(tip, label=state)
                tip = graph.add(tip)
            graph.add(tip, label=observed[-2])
            graph.add(tip, label=observed[-1])
    return graph


def direct_cost(parts, root_states, tables):
    state = {v: parts.graph.labels[v] if parts.graph.labels[v] is not None else root_states[v]
             for v in parts.base}
    return (sum(state[u] != state[v] for u, v in parts.base_edges)
            + sum(tables[h][state[u], state[v]] for h, u, v in parts.reticulations))


def check_lineages(parts, assignment, expected):
    lineage = binary_lineages(parts, assignment)
    assert set(lineage) == set(range(len(parts.graph.labels)))
    assert len(lineage[parts.graph.root]) == 1
    parents = [[] for _ in parts.graph.labels]
    for u, v in parts.graph.edges:
        parents[v].append(u)
    cost = 0
    for v, source in enumerate(parents):
        label = parts.graph.labels[v]
        if label is not None:
            assert lineage[v] == {label}
        if source:
            assert len(lineage[v]) <= sum(len(lineage[u]) for u in source)
            cost += len(lineage[v] - set().union(*(lineage[u] for u in source)))
    assert cost == expected


def exhaustive_deletion(energy):
    edges = tuple(energy.edge)
    for k in range(len(edges)+1):
        for excluded in combinations(edges, k):
            if switching(energy, excluded) is not None:
                return excluded


def binary_case(graph, exhaustive=True):
    parts = decompose(graph)
    energy = binary_energy(parts)
    tables = pair_tables(parts, (0, 1))
    negative_endpoints = [v for pair, w in energy.edge.items() if w < 0 for v in pair]
    assert len(negative_endpoints) == len(set(negative_endpoints))
    exact = pps(graph).solve(True)
    cover = ternary_cover(energy)
    optimum, assignment = solve_binary(energy)
    assert isclose(optimum, 2*exact, abs_tol=1e-8)
    check_lineages(parts, assignment, exact)
    if exhaustive:
        deleted = minimum_deletion(energy)
        assert len(deleted) == len(exhaustive_deletion(energy))
        for row in product((0, 1), repeat=len(energy.unary)):
            reference_bits = dict(zip(energy.unary, row, strict=True))
            assert energy.value(reference_bits) == 2*direct_cost(parts, reference_bits, tables)
            z = cover.extend(reference_bits)
            assert cover.bits(z) == reference_bits
            assert cover.correction + cover.metric.value(z) == energy.value(reference_bits)
        assert solve_binary(energy, deleted)[0] == optimum


def multiple_labels(graph, alphabet):
    parts = decompose(graph)
    tables = pair_tables(parts, alphabet)
    for table in tables.values():
        for a, b in product(alphabet, repeat=2):
            assert table[a, b] == table[b, a]
            assert table[a, b] <= table[a, a] <= table[a, b] + 1
    free = [v for v in parts.base if graph.labels[v] is None]
    candidates = []
    for row in product(alphabet, repeat=len(free)):
        assignment = dict(zip(free, row, strict=True))
        candidates.append(direct_cost(parts, assignment, tables))
    assert isclose(min(candidates), pps(graph, alphabet).solve(True), abs_tol=1e-8)
    for row in product(alphabet, repeat=len(free)):
        fixed = pps(graph, alphabet)
        assignment = dict(zip(free, row, strict=True))
        fixed.equalities.extend(({("a", v, s): 1}, 1) for v, s in assignment.items())
        assert isclose(direct_cost(parts, assignment, tables), fixed.solve(True), abs_tol=1e-8)


def arbitrary_signs():
    vertices = range(4)
    pairs = tuple(combinations(vertices, 2))
    for signs in product((-1, 0, 1), repeat=len(pairs)):
        edges = {e: w for e, w in zip(pairs, signs, strict=True) if w}
        energy = Energy({v: (-v, v % 2) for v in vertices}, edges, -1)
        deletion = minimum_deletion(energy)
        assert switching(energy, deletion) is not None
        assert len(deletion) == len(exhaustive_deletion(energy))
        optimum = min(energy.value(dict(enumerate(x))) for x in product((0, 1), repeat=4))
        cost, x = solve_binary(energy, deletion)
        assert cost == energy.value(x) == optimum


def main():
    check_uniform()
    arbitrary_signs()
    random = Random(451)
    networks = [alternating_spine(length).graph for length in range(2, 5)]
    gate = match_spine([(0,3),(1,2)], [(0,), (0,1)])
    closed = match_spine([(0,3),(1,2)], [(0,), (1,)])
    assert switching(binary_energy(decompose(gate))) is not None
    assert switching(binary_energy(decompose(closed))) is None
    assert switching(binary_energy(decompose(normal_spines(1).graph))) is None
    networks += [gate, closed, normal_spines(1).graph]
    for m in range(1, 5):
        for _ in range(8):
            vertices = list(range(2*m))
            random.shuffle(vertices)
            match = tuple(zip(vertices[::2], vertices[1::2], strict=True))
            samples = [random.choice([(0,), (1,), (0,1)]) for _ in match]
            networks.append(match_spine(match, samples, random.randrange(2)))
    for i, graph in enumerate(networks):
        binary_case(graph, exhaustive=i != 5)
    for matching, sample in ([((0,1),(2,3)), ((0,1,2),(0,2))],
                             [((0,3),(1,2)), ((1,2),(0,1))],
                             [((0,1),), ((0,1,2),)]):
        multiple_labels(match_spine(matching, sample), (0, 1, 2))
    print("Uniform labeling, signed cuts, balance deletion and native PPS checks passed.")


if __name__ == "__main__":
    main()
