"""Cross-check the two leading coefficients against every automorphism in a small census.

Requires NetworkX and the adjacent vaniersel2026-metropolishastings.1-network-symmetry-counting directory for its network generator.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from random import Random
from runpy import run_path
import sys

import networkx as nx

from priors import cycles, quotient_volume

symmetry_counting = Path(__file__).resolve().parents[1] / "vaniersel2026-metropolishastings.1-network-symmetry-counting"
sys.path.append(str(symmetry_counting))
generators = run_path(str(symmetry_counting / "verify.py"))


def coefficient_counts(graph, labels):
    """Count twin pairs and pairs of twin pairs connected by four arcs."""
    by_neighborhood = defaultdict(list)
    for v in graph:
        if v not in labels and graph.in_degree(v) and graph.out_degree(v):
            key = frozenset(graph.predecessors(v)), frozenset(graph.successors(v))
            by_neighborhood[key].append(v)
    pairs = [pair for group in by_neighborhood.values() for pair in combinations(group, 2)]
    squares = sum(all(graph.has_edge(a, b) for a, b in product(first, second))
                  or all(graph.has_edge(b, a) for a, b in product(first, second))
                  for first, second in combinations(pairs, 2))
    return len(pairs), squares


def arc_permutations(graph, labels):
    nx.set_node_attributes(graph, {v: (v in labels, labels.get(v)) for v in graph}, "taxon")
    matcher = nx.algorithms.isomorphism.DiGraphMatcher(
        graph, graph, node_match=lambda u, v: u["taxon"] == v["taxon"])
    edges = list(graph.edges)
    index = {arc: i for i, arc in enumerate(edges)}
    for f in matcher.isomorphisms_iter():
        yield tuple(index[f[u], f[v]] for u, v in edges)


def check(graph, labels):
    group = list(arc_permutations(graph, labels))
    low = Counter()
    for p in group:
        moving = [len(cycle) for cycle in cycles(p) if len(cycle) > 1]
        defect = sum(moving) - len(moving)
        low[defect] += 1
        if defect in (3, 4):
            assert moving == [2] * defect
        elif defect:
            assert sum(moving) >= 10
    t, u = coefficient_counts(graph, labels)
    assert (low[0], low[1], low[2], low[3], low[4]) == (1, 0, 0, t, u)
    atoms = [Fraction(1, 2), Fraction(1, 3)]  # remaining mass is atomless
    collision = sum(p * p for p in atoms)
    remainder = len(group)*quotient_volume(group, atoms) - 1 - t*collision**3 - u*collision**4
    assert 0 <= remainder <= (len(group) - 1 - t - u)*collision**5
    return low


def quintic_example():
    """The sole nonidentity symmetry exchanges u,v and x,y and moves ten arcs."""
    graph = nx.DiGraph([("rho", "P"), ("P", "u"), ("P", "v"), ("u", "H"),
                        ("v", "H"), ("u", "x"), ("v", "y"), ("x", "C"),
                        ("x", "D"), ("y", "C"), ("y", "D"),
                        ("H", "A"), ("C", "B"), ("D", "E")])
    return graph, {v: v for v in ("A", "B", "E")}


def main():
    census = Counter()
    for n in range(2, 11, 2):
        for graph, labels in generators["all_topologically_numbered"](n):
            counts = check(graph, labels)
            census["graphs"] += 1
            census.update(counts)
    print("Full topologically numbered census through ten vertices:", dict(census))
    rng = Random(253)
    for _ in range(200):
        check(*generators["random_network"](rng, rng.randint(2, 6), rng.randint(0, 7)))
    for b in range(1, 7):
        check(*generators["chain"](b))
    dihedral = check(*generators["batle_dihedral"]())
    print("200 seeded networks, six symmetric chains and the dihedral example passed.")
    print("Dihedral defect distribution:", dict(sorted(dihedral.items())))
    assert check(*quintic_example()) == {0: 1, 5: 1}
    print("Sharp remainder witness: one identity and one five-transposition symmetry.")


if __name__ == "__main__":
    main()
