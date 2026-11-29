"""Support-tree counting and a second leaf-fixed automorphism algorithm."""

from dataclasses import dataclass
from itertools import product

import networkx as nx

from automorphisms import ordered_code, validate


@dataclass
class Factor:
    # A path has one more parent than reticulations. A cycle repeats its
    # initial parent at the end. Both lists follow the incidence component.
    parents: list
    reticulations: list
    cuts: range

    def choose(self, cut, selected):
        for i, vertex in enumerate(self.reticulations):
            selected[vertex] = self.parents[i + int(i < cut)]


def support_factors(graph):
    # Use distinct parent and child copies, including when reticulations stack.
    incidence = nx.Graph()
    for v in graph:
        if graph.in_degree(v) == 2:
            for p in graph.predecessors(v):
                incidence.add_edge((0, p), (1, v))
    factors = []
    for component in nx.connected_components(incidence):
        ends = [u for u in component if incidence.degree(u) == 1]
        start = ends[0] if ends else next(u for u in component if u[0] == 0)
        walk = [start]
        prev, here = None, start
        while True:
            nxt = next((x for x in incidence[here] if x != prev), None)
            if nxt is None:
                break
            walk.append(nxt)
            if nxt == start:
                break
            prev, here = here, nxt
        parents = [v for side, v in walk if side == 0]
        reticulations = [v for side, v in walk if side == 1]
        t = len(reticulations)
        if not ends:
            cuts = range(0, t + 1, t)
        else:
            left_forced = graph.out_degree(parents[0]) == 1
            right_forced = graph.out_degree(parents[-1]) == 1
            cuts = range(t if right_forced else 0, 1 if left_forced else t + 1)
        factors.append(Factor(parents, reticulations, cuts))
    return factors


def count_via_support(graph, labels):
    """Return (number of support trees, group order or None if there are none)."""
    order = validate(graph, labels)
    factors = support_factors(graph)
    if any(not f.cuts for f in factors):
        return 0, None
    total = 1
    for factor in factors:
        total *= len(factor.cuts)
    if total % 2 == 1:
        return total, 1
    sinks = list(labels)
    # Each leaf is fixed by its position in the sink list, and no additional
    # colors are required in the support-tree version.
    colors = dict.fromkeys(order, 0)
    parents = {v: tuple(graph.predecessors(v)) for v in order}
    reference = None
    matches = 0
    for cuts in product(*(factor.cuts for factor in factors)):
        selected = {}
        for cut, factor in zip(cuts, factors):
            factor.choose(cut, selected)
        flips = {v for v, p in selected.items() if p != parents[v][0]}
        code = ordered_code(sinks, parents, colors, flips)
        if reference is None:
            reference = code
        matches += int(code == reference)
    return total, matches


def odd_support_count(graph):
    """Linear parity test using small local factor sizes throughout."""
    return all(len(f.cuts) % 2 for f in support_factors(graph))
