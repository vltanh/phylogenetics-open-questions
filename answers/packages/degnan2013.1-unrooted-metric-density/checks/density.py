"""Exact metric operations for a fixed, piecewise-constant species model.

The prototype accepts positive rational branch lengths.  It returns an exact
rational coalescent prefactor and integrated hazard, plus an integer/rational
Jacobian certificate.  The final logarithm is a floating-point convenience.
It does not estimate a species tree, mutation rates, or gene-tree error.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from collections import defaultdict
from math import log


def is_leaf(tree):
    return not isinstance(tree, tuple)


def leaves(tree):
    return frozenset([tree]) if is_leaf(tree) else leaves(tree[0]) | leaves(tree[1])


def shape_messages(tree):
    if is_leaf(tree):
        return 1, 1
    dl, el = shape_messages(tree[0])
    dr, er = shape_messages(tree[1])
    d = dl * er + el * dr
    return d, d + el * er


@dataclass
class SpeciesModel:
    tree: object
    times: dict
    mutation: dict
    coalescence: dict

    def __post_init__(self):
        self.times = dict(self.times)
        self.children, self.parent = {}, {}

        def visit(tree):
            c = leaves(tree)
            if is_leaf(tree):
                if self.times.setdefault(c, Q(0)) != 0:
                    raise ValueError("Sampling times must be zero")
                self.children[c] = ()
            else:
                a, b = visit(tree[0]), visit(tree[1])
                if a & b:
                    raise ValueError("Species labels must be unique")
                self.children[c] = (a, b)
                self.parent[a] = self.parent[b] = c
                if not (self.times[a] < self.times[c] and self.times[b] < self.times[c]):
                    raise ValueError("Species times must strictly increase toward the root")
            return c

        self.root = visit(self.tree)
        for c in self.children:
            if self.mutation[c] <= 0 or self.coalescence[c] <= 0:
                raise ValueError("All rates must be positive")
        self.potential = {self.root: Q(0)}

        def descend(c):
            for d in self.children[c]:
                self.potential[d] = self.potential[c] - self.mutation[d] * (
                    self.times[c] - self.times[d])
                descend(d)

        descend(self.root)
        baseline = min(self.potential[frozenset([x])] for x in self.root)
        self.potential = {c: x - baseline for c, x in self.potential.items()}

    def lca(self, taxa):
        taxa = frozenset(taxa)
        return min((c for c in self.children if taxa <= c), key=len)

    def population(self, taxa, time):
        c = self.lca(taxa)
        if time < self.times[c]:
            raise ValueError("A gene event lies below its species LCA")
        while c in self.parent and time >= self.times[self.parent[c]]:
            c = self.parent[c]
        return c

    def value(self, taxa, time):
        c = self.population(taxa, time)
        return self.potential[c] + self.mutation[c] * (time - self.times[c])

    def inverse(self, taxa, value):
        c = self.lca(taxa)
        if value < self.potential[c]:
            raise ValueError("Corrected event height is below its species LCA")
        while c in self.parent and value >= self.potential[self.parent[c]]:
            c = self.parent[c]
        return self.times[c] + (value - self.potential[c]) / self.mutation[c], c


def gene_nodes(tree):
    """Postorder internal clusters and parent relation."""
    order, children, parent = [], {}, {}

    def visit(t):
        c = leaves(t)
        if not is_leaf(t):
            a, b = visit(t[0]), visit(t[1])
            if a & b:
                raise ValueError("Gene copies must have unique sample labels")
            children[c] = (a, b)
            parent[a] = parent[b] = c
            order.append(c)
        return c

    root = visit(tree)
    return order, children, parent, root


def weighted_unrooted(tree, times, model, sample_species=None):
    """Integrate species-branch rates, then suppress the root."""
    sample_species = sample_species or {x: x for x in leaves(tree)}
    order, children, parent, root = gene_nodes(tree)
    if not order or any(times[p] <= (times[c] if c in children else 0)
                        for c, p in parent.items()):
        raise ValueError("The root and every parent must predate both children")
    heights = {}
    for c in set(order) | {frozenset([x]) for x in leaves(tree)}:
        species = {sample_species[x] for x in c}
        heights[c] = model.value(species, times.get(c, Q(0)))
    graph = {c: {} for c in heights if c != root}
    for c, p in parent.items():
        if p != root:
            w = heights[p] - heights[c]
            if w <= 0:
                raise ValueError("Nonpositive gene edge")
            graph[c][p] = graph[p][c] = w
    a, b = children[root]
    w = 2 * heights[root] - heights[a] - heights[b]
    if w <= 0:
        raise ValueError("Nonpositive suppressed edge")
    graph[a][b] = graph[b][a] = w
    return graph


def rooted_from_metric(graph, leaf_offsets):
    """Exact pendant correction and midpoint root. Rejects boundary roots."""
    for u, vs in graph.items():
        if len(vs) not in (1, 3) or any(
                u == v or w <= 0 or graph.get(v, {}).get(u) != w for v, w in vs.items()):
            raise ValueError("Expected a positive symmetric binary tree")
    corrected = {u: dict(vs) for u, vs in graph.items()}
    tip_nodes = [u for u, vs in corrected.items() if len(vs) == 1]
    if len(tip_nodes) < 2:
        raise ValueError("A metric tree needs at least two tips")
    for u in tip_nodes:
        if len(u) != 1:
            raise ValueError("Every tip must carry one sample label")
        x = next(iter(u))
        v = next(iter(corrected[u]))
        corrected[u][v] += leaf_offsets[x]
        corrected[v][u] = corrected[u][v]

    def distances(start):
        dist, prev = {start: Q(0)}, {start: None}
        stack = [start]
        while stack:
            u = stack.pop()
            for v, w in corrected[u].items():
                if v == prev[u]:
                    continue
                if v in dist or w <= 0:
                    raise ValueError("Not a positive weighted tree")
                dist[v], prev[v] = dist[u] + w, u
                stack.append(v)
        if len(dist) != len(corrected):
            raise ValueError("Disconnected graph")
        return dist, prev

    d, _ = distances(tip_nodes[0])
    a = max(tip_nodes, key=d.__getitem__)
    d, prev = distances(a)
    b = max(tip_nodes, key=d.__getitem__)
    height = d[b] / 2
    v = b
    while d[prev[v]] > height:
        v = prev[v]
    u = prev[v]
    if d[u] == height or d[v] == height:
        raise ValueError("Root at a vertex: measure-zero binary boundary")
    root = object()
    left, right = height - d[u], d[v] - height
    del corrected[u][v]
    del corrected[v][u]
    corrected[root] = {u: left, v: right}
    corrected[u][root], corrected[v][root] = left, right
    z, order, child = {}, [], {}

    def visit(v, p, distance):
        descendants = []
        for w, edge in corrected[v].items():
            if w != p:
                descendants.append(visit(w, v, distance + edge))
        if not descendants:
            if distance != height:
                raise ValueError("Corrected metric is not ultrametric")
            return next(iter(v))
        if len(descendants) != 2:
            raise ValueError("The corrected rooted tree is not binary")
        tree = tuple(sorted(descendants, key=lambda t: repr(sorted(leaves(t)))))
        c = leaves(tree)
        z[c] = height - distance
        order.append(c)
        child[c] = tuple(leaves(x) for x in tree)
        return tree

    tree = visit(root, None, Q(0))
    return tree, z, child


def rooted_density_certificate(tree, times, model, sample_species):
    """Multiply the event rates by the exponential survival factor.

    The hazard is computed from actual active lineage intervals in each
    ancestral population.
    """
    order, children, parent, root = gene_nodes(tree)
    terminal = {frozenset([x]) for x in leaves(tree)}
    all_times = {Q(0), *(times[c] for c in order)}
    all_times.update(t for t in model.times.values() if t <= times[root])
    grid = sorted(all_times)
    hazard = Q(0)
    for start, end in zip(grid, grid[1:]):
        middle = (start + end) / 2
        counts = defaultdict(int)
        for c in (set(order) | terminal) - {root}:
            if times.get(c, Q(0)) <= middle < times[parent[c]]:
                species = {sample_species[x] for x in c}
                counts[model.population(species, middle)] += 1
        hazard += (end - start) * sum(
            Q(k * (k - 1), 2) * model.coalescence[p] for p, k in counts.items())
    prefactor, rates = Q(1), Q(1)
    for c in order:
        population = model.population({sample_species[x] for x in c}, times[c])
        prefactor *= model.coalescence[population]
        rates *= model.mutation[population]
    return prefactor, hazard, rates


def unrooted_density_certificate(graph, model, sample_species=None):
    labels = [next(iter(u)) for u, vs in graph.items() if len(vs) == 1]
    sample_species = sample_species or {x: x for x in labels}
    offsets = {x: model.potential[frozenset([sample_species[x]])] for x in labels}
    tree, z, _ = rooted_from_metric(graph, offsets)
    times, populations = {}, {}
    for c, value in z.items():
        times[c], populations[c] = model.inverse({sample_species[x] for x in c}, value)
    _, children, parent, _ = gene_nodes(tree)
    if any(times[p] <= (times[c] if c in children else 0) for c, p in parent.items()):
        raise ValueError("Event times violate ancestry")
    prefactor, hazard, rates = rooted_density_certificate(tree, times, model, sample_species)
    d_left, _ = shape_messages(tree[0])
    d_right, _ = shape_messages(tree[1])
    jacobian_squared = 4 * d_left * d_right * rates ** 2
    return {
        "tree": tree,
        "times": times,
        "populations": populations,
        "prefactor": prefactor,
        "hazard": hazard,
        "jacobian_squared": jacobian_squared,
        "log_density": log(float(prefactor)) - float(hazard) - log(float(jacobian_squared)) / 2,
    }
