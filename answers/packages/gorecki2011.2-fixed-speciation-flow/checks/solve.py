#!/usr/bin/env python3
"""Exact fixed-speciation flow for the DrML count likelihood.

Only the Python standard library is used. All objective comparisons use Fraction.
The exponential part enumerates subsets of LCA-speciation candidates, never
duplication assignments. A fixed count request uses ordinary capacitated matching.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import json
from math import prod
from typing import Any


class Tree:
    """Preorder integer IDs; input is a label or a pair of child trees."""
    def __init__(self, raw: Any):
        self.parent: list[int] = []
        self.children: list[list[int]] = []
        self.label: list[str | None] = []
        self.depth: list[int] = []
        pending = [(raw, -1)]
        while pending:
            item, parent = pending.pop()
            v = len(self.parent)
            self.parent.append(parent)
            self.children.append([])
            self.depth.append(0 if parent < 0 else self.depth[parent] + 1)
            if parent >= 0:
                self.children[parent].append(v)
            if isinstance(item, str):
                self.label.append(item)
            elif isinstance(item, (list, tuple)) and len(item) == 2:
                self.label.append(None)
                pending.extend([(item[1], v), (item[0], v)])
            else:
                raise ValueError("a tree is a string label or a pair of trees")
        self.size = len(self.parent)
        self.end = [v + 1 for v in range(self.size)]
        for v in range(self.size - 1, 0, -1):
            p = self.parent[v]
            self.end[p] = max(self.end[p], self.end[v])
        self.internal = [v for v in range(self.size) if self.children[v]]
        self.leaves = [v for v in range(self.size) if not self.children[v]]

    def above(self, u: int, v: int) -> bool:
        return u <= v < self.end[u]

    def lca(self, u: int, v: int) -> int:
        while self.depth[u] > self.depth[v]:
            u = self.parent[u]
        while self.depth[v] > self.depth[u]:
            v = self.parent[v]
        while u != v:
            u, v = self.parent[u], self.parent[v]
        return u

    def ancestors(self, v: int) -> list[int]:
        result = []
        while v >= 0:
            result.append(v)
            v = self.parent[v]
        return result


class Instance:
    def __init__(self, gene: Any, species: Any):
        self.gene, self.species = Tree(gene), Tree(species)
        G, S = self.gene, self.species
        leaves = {S.label[v]: v for v in S.leaves}
        if len(leaves) != len(S.leaves):
            raise ValueError("species leaf labels must be unique")
        self.mu = [0] * G.size
        for v in reversed(range(G.size)):
            if G.children[v]:
                self.mu[v] = S.lca(*(self.mu[c] for c in G.children[v]))
            else:
                if G.label[v] not in leaves:
                    raise ValueError("every gene label must occur in the species tree")
                self.mu[v] = leaves[G.label[v]]
        self.candidates = [v for v in G.internal
                           if all(self.mu[c] != self.mu[v] for c in G.children[v])]

    def domains(self, sigma: set[int]) -> tuple[list[int], dict[int, list[int]]]:
        if not sigma <= set(self.candidates):
            raise ValueError("selected speciations must be LCA-speciation candidates")
        G, S = self.gene, self.species
        lower = [0] * G.size
        for v in range(1, G.size):
            p = G.parent[v]
            lower[v] = max(lower[p], S.depth[self.mu[p]] + 1 if p in sigma else 0)
        duplicates = [v for v in G.internal if v not in sigma]
        domains = {v: [s for s in S.ancestors(self.mu[v]) if S.depth[s] >= lower[v]]
                   for v in duplicates}
        return duplicates, domains

    def reconciles(self, sigma: set[int], mapping: list[int]) -> bool:
        G, S = self.gene, self.species
        if len(mapping) != G.size or not sigma <= set(self.candidates):
            return False
        if any(not 0 <= x < S.size for x in mapping):
            return False
        if any(mapping[v] != self.mu[v] for v in G.leaves):
            return False
        if any(not S.above(mapping[G.parent[v]], mapping[v]) for v in range(1, G.size)):
            return False
        return all(mapping[v] == self.mu[v] and
                   all(mapping[c] != mapping[v] for c in G.children[v]) for v in sigma)

    def normalize(self, sigma: set[int], mapping: list[int]) -> tuple[list[int], int]:
        duplicates, domains = self.domains(sigma)
        f = mapping[:]
        if any(f[v] not in domains[v] for v in duplicates):
            raise ValueError("mapping is not an interval assignment")
        if any(f[v] != self.mu[v] for v in range(self.gene.size) if v not in domains):
            raise ValueError("a leaf or selected speciation is not fixed")
        swaps = 0
        for u in duplicates:  # inherited preorder
            v = min((v for v in duplicates if self.gene.above(u, v)),
                    key=lambda v: self.species.depth[f[v]])
            if self.species.depth[f[v]] < self.species.depth[f[u]]:
                f[u], f[v] = f[v], f[u]
                swaps += 1
        assert self.reconciles(sigma, f)
        assert self.counts(sigma, f) == self.counts(sigma, mapping)
        return f, swaps

    def counts(self, sigma: set[int], mapping: list[int]) -> list[int]:
        counts = [0] * self.species.size
        for v in self.gene.internal:
            if v not in sigma:
                counts[mapping[v]] += 1
        return counts


@dataclass
class Edge:
    to: int
    reverse: int
    capacity: int
    gain: Fraction


class ProductFlow:
    """Successive best augmenting paths in the multiplicative ordered group Q>0."""
    def __init__(self, size: int):
        self.graph: list[list[Edge]] = [[] for _ in range(size)]
        self.augmentations = 0

    def add(self, u: int, v: int, capacity: int, gain: Fraction = Fraction(1)) -> int:
        if gain <= 0:
            raise ValueError("residual gains must be strictly positive")
        i = len(self.graph[u])
        j = len(self.graph[v])
        self.graph[u].append(Edge(v, j, capacity, gain))
        self.graph[v].append(Edge(u, i, 0, 1 / gain))
        return i

    def augment(self, source: int, sink: int) -> bool:
        size = len(self.graph)
        value: list[Fraction | None] = [None] * size
        value[source] = Fraction(1)
        trace: list[list[tuple[int, int] | None]] = []
        for _ in range(size - 1):
            new = value[:]
            previous: list[tuple[int, int] | None] = [None] * size
            for u, edges in enumerate(self.graph):
                if value[u] is None:
                    continue
                for i, edge in enumerate(edges):
                    if edge.capacity:
                        candidate = value[u] * edge.gain
                        if new[edge.to] is None or candidate > new[edge.to]:
                            new[edge.to] = candidate
                            previous[edge.to] = (u, i)
            value = new
            trace.append(previous)
        if value[sink] is None:
            return False
        path = []
        v = sink
        for previous in reversed(trace):
            if previous[v] is not None:
                u, i = previous[v]
                path.append((u, i))
                v = u
        assert v == source
        path.reverse()
        # A best walk can contain gain-one cycles; remove them before augmentation.
        simple: list[tuple[int, int]] = []
        nodes = [source]
        positions = {source: 0}
        for u, i in path:
            w = self.graph[u][i].to
            if w in positions:
                keep = positions[w]
                for removed in nodes[keep + 1:]:
                    del positions[removed]
                nodes = nodes[:keep + 1]
                simple = simple[:keep]
            else:
                simple.append((u, i))
                positions[w] = len(nodes)
                nodes.append(w)
        assert nodes[-1] == sink
        for u, i in simple:
            edge = self.graph[u][i]
            assert edge.capacity > 0
            edge.capacity -= 1
            self.graph[edge.to][edge.reverse].capacity += 1
        self.augmentations += 1
        return True

    def potentials(self) -> list[Fraction]:
        """Exact certificate that every residual directed cycle has gain at most one."""
        values = [Fraction(1)] * len(self.graph)
        for _ in range(len(self.graph) - 1):
            new = values[:]
            for u, edges in enumerate(self.graph):
                for edge in edges:
                    if edge.capacity:
                        new[edge.to] = max(new[edge.to], values[u] * edge.gain)
            values = new
        assert all(not edge.capacity or values[u] * edge.gain <= values[edge.to]
                   for u, edges in enumerate(self.graph) for edge in edges)
        return values

    def reachable(self, source: int) -> set[int]:
        reached, pending = {source}, [source]
        while pending:
            for edge in self.graph[pending.pop()]:
                if edge.capacity and edge.to not in reached:
                    reached.add(edge.to)
                    pending.append(edge.to)
        return reached


def solve_fixed(instance: Instance, sigma: set[int], marginals: list[list[Fraction]] | None = None,
                counts: list[int] | None = None) -> dict[str, Any]:
    duplicates, domains = instance.domains(sigma)
    d, species_count = len(duplicates), instance.species.size
    if counts is not None:
        if (len(counts) != species_count or any(type(c) is not int or c < 0 for c in counts)
                or sum(counts) != d):
            return {"feasible": False, "reason": "duplication counts must be nonnegative and total d"}
        capacities = counts[:]
    else:
        if marginals is None or len(marginals) != species_count:
            raise ValueError("one marginal-ratio row is required per species vertex")
        for row in marginals:
            if len(row) < d or any(x < 0 for x in row) or any(a < b for a, b in zip(row, row[1:])):
                raise ValueError("marginal ratios must be nonnegative, nonincreasing, and sufficiently long")
        capacities = [sum(q > 0 for q in row[:d]) for row in marginals]
    source, first_gene, first_species, sink = 0, 1, d + 1, d + species_count + 1
    flow = ProductFlow(sink + 1)
    references = {}
    for i, v in enumerate(duplicates):
        flow.add(source, first_gene + i, 1)
        for s in domains[v]:
            references[i, s] = flow.add(first_gene + i, first_species + s, 1)
    for s in range(species_count):
        if counts is not None:
            flow.add(first_species + s, sink, counts[s])
        else:
            for q in marginals[s][:d]:
                if q:
                    flow.add(first_species + s, sink, 1, q)
    while flow.augmentations < d and flow.augment(source, sink):
        pass
    if flow.augmentations != d:
        reached = flow.reachable(source)
        subset = [v for i, v in enumerate(duplicates) if first_gene + i in reached]
        neighborhood = sorted({s for v in subset for s in domains[v]})
        assert len(subset) > sum(capacities[s] for s in neighborhood)
        obstruction = {"genes": subset, "species": neighborhood,
                       "capacity": sum(capacities[s] for s in neighborhood)}
        if counts is not None:
            return {"feasible": False, "reason": "Hall deficit", **obstruction}
        mapping = instance.mu[:]
        assert instance.reconciles(sigma, mapping)
        return {"feasible": True, "positive_score_feasible": False,
                "reason": "the fixed event set has maximum likelihood zero",
                "sigma": sorted(sigma), "mapping": mapping, "interval_assignment": mapping[:],
                "counts": instance.counts(sigma, mapping), "score": Fraction(0),
                "hall_certificate": obstruction, "swaps": 0,
                "augmentations": flow.augmentations}
    assignment = instance.mu[:]
    for i, v in enumerate(duplicates):
        selected = [s for s in domains[v]
                    if flow.graph[first_gene + i][references[i, s]].capacity == 0]
        assert len(selected) == 1
        assignment[v] = selected[0]
    normalized, swaps = instance.normalize(sigma, assignment)
    actual_counts = instance.counts(sigma, normalized)
    score = Fraction(1) if counts is not None else prod(
        (prod(marginals[s][:actual_counts[s]], start=Fraction(1))
         for s in range(species_count)), start=Fraction(1))
    dual = flow.potentials()
    # An explicitly checkable list of the residual inequalities pi[u]*gain <= pi[v].
    certificate = {"potentials": [str(q) for q in dual],
                   "residual": [[u, e.to, str(e.gain)]
                                for u, edges in enumerate(flow.graph) for e in edges if e.capacity]}
    result = {"feasible": True, "sigma": sorted(sigma), "mapping": normalized,
            "interval_assignment": assignment, "counts": actual_counts, "score": score,
            "swaps": swaps, "augmentations": flow.augmentations, "certificate": certificate}
    if counts is None:
        result["positive_score_feasible"] = True
    return result


def verify_certificate(certificate: dict[str, Any]) -> bool:
    p = [Fraction(x) for x in certificate["potentials"]]
    return all(x > 0 for x in p) and all(p[u] * Fraction(q) <= p[v]
                                            for u, v, q in certificate["residual"])


def verify_fixed_certificate(instance: Instance, result: dict[str, Any],
                             marginals: list[list[Fraction]] | None = None,
                             counts: list[int] | None = None) -> bool:
    """Rebuild all residual inequalities from the input and primal witness.

    The certificate's supplied residual-edge list is not trusted. Marginal arcs
    are canonically taken as a prefix; equal-ratio exchanges preserve the dual.
    """
    if not result.get('feasible'):
        return False
    sigma = set(result['sigma'])
    duplicates, domains = instance.domains(sigma)
    f = result['interval_assignment']
    if len(f) != instance.gene.size or any(f[g] not in domains[g] for g in duplicates):
        return False
    if any(f[g] != instance.mu[g] for g in range(instance.gene.size) if g not in domains):
        return False
    actual = instance.counts(sigma, f)
    if actual != result['counts'] or (counts is not None and actual != counts):
        return False
    if not instance.reconciles(sigma, result['mapping']):
        return False
    if instance.counts(sigma, result['mapping']) != actual:
        return False
    d, species_count = len(duplicates), instance.species.size
    expected = Fraction(1) if counts is not None else prod(
        (prod(marginals[s][:actual[s]], start=Fraction(1))
         for s in range(species_count)), start=Fraction(1))
    if result.get('positive_score_feasible') is False:
        if counts is not None or result['score'] != 0 or expected != 0:
            return False
        obstruction = result['hall_certificate']
        subset = obstruction['genes']
        if len(subset) != len(set(subset)) or not set(subset) <= set(duplicates):
            return False
        neighborhood = {s for g in subset for s in domains[g]}
        capacity = sum(sum(q > 0 for q in marginals[s][:d]) for s in neighborhood)
        return (set(obstruction['species']) == neighborhood and
                obstruction['capacity'] == capacity and len(subset) > capacity)
    source, first_gene, first_species, sink = 0, 1, d + 1, d + species_count + 1
    prices = [Fraction(x) for x in result['certificate']['potentials']]
    if len(prices) != sink + 1 or any(x <= 0 for x in prices):
        return False
    def check(u, v, gain=Fraction(1)):
        return prices[u] * gain <= prices[v]
    for i, g in enumerate(duplicates):
        vertex = first_gene + i
        if not check(vertex, source):
            return False
        for s in domains[g]:
            species_vertex = first_species + s
            if not (check(species_vertex, vertex) if s == f[g]
                    else check(vertex, species_vertex)):
                return False
    for s in range(species_count):
        vertex = first_species + s
        if counts is not None:
            if counts[s] and not check(sink, vertex):
                return False
        else:
            for j, q in enumerate(marginals[s][:d]):
                if j < actual[s]:
                    if q <= 0 or not check(sink, vertex, 1 / q):
                        return False
                elif q > 0 and not check(vertex, sink, q):
                    return False
    return expected == result['score']


def poisson_marginals(instance: Instance, means: list[Any]) -> list[list[Fraction]]:
    n = len(instance.gene.internal)
    if len(means) != instance.species.size:
        raise ValueError("one Poisson mean is required per species vertex, in preorder")
    theta = [Fraction(x) for x in means]
    if any(x < 0 for x in theta):
        raise ValueError("Poisson means must be nonnegative")
    return [[x / j for j in range(1, n + 1)] for x in theta]


def optimize(instance: Instance, marginals: list[list[Fraction]], certificates: bool = False) -> dict[str, Any]:
    best = None
    audit = []
    candidates = instance.candidates
    for size in range(len(candidates) + 1):
        for selected in combinations(candidates, size):
            result = solve_fixed(instance, set(selected), marginals=marginals)
            if result["feasible"] and (best is None or result["score"] > best["score"]):
                best = result
            if certificates:
                audit.append(result)
    if best is None:
        sigma = set(candidates)
        best = {"feasible": True, "sigma": sorted(sigma), "mapping": instance.mu[:],
                "counts": instance.counts(sigma, instance.mu), "score": Fraction(0),
                "reason": "every event choice has a positive-support Hall deficit"}
    best = dict(best)
    best["event_choices"] = 2 ** len(candidates)
    if certificates:
        best["event_certificates"] = audit
    return best


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON with gene, species, and means or marginals")
    parser.add_argument("--certificates", action="store_true")
    args = parser.parse_args()
    with open(args.input) as handle:
        data = json.load(handle)
    instance = Instance(data["gene"], data["species"])
    if "counts" in data:
        result = solve_fixed(instance, set(data.get("sigma", [])), counts=data["counts"])
    else:
        marginals = ([[Fraction(q) for q in row] for row in data["marginals"]]
                     if "marginals" in data else poisson_marginals(instance, data["means"]))
        result = (solve_fixed(instance, set(data["sigma"]), marginals=marginals)
                  if "sigma" in data else optimize(instance, marginals, args.certificates))
    print(json.dumps(result, default=str, indent=2))


if __name__ == "__main__":
    main()
