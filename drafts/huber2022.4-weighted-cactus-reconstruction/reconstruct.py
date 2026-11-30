#!/usr/bin/env python3
"""Recover a positive unicyclic binary network from exact leaf-pair path multisets.

Library functions accept a sequence of distinct hashable taxa and a dictionary keyed
by unordered pairs (tuples also work). Each value is a sequence of one or two
lengths, given as integers, Fractions, or rational strings. Equal paths of the same
length must appear twice. The CLI reads {"taxa": [...], "pairs": [[a,b,[...]], ...]}
from a file or standard input and prints all feasible weighted networks as JSON.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import json
import sys


def rational(x):
    if isinstance(x, (int, str, Fraction)) and not isinstance(x, bool):
        try:
            return Fraction(x)
        except ZeroDivisionError as error:
            raise ValueError(f'zero denominator in {x!r}') from error
    raise ValueError(f'expected an integer, Fraction, or rational string, got {x!r}')


def read_pairs(labels, pairs, allowed=None):
    labels = tuple(labels)
    minimum = 2 if allowed is None else 3
    if len(labels) < minimum or len(set(labels)) != len(labels):
        raise ValueError(f'at least {minimum} distinct taxa are required')
    index = {x: i for i, x in enumerate(labels)}
    table = {}
    for key, values in pairs.items():
        tags = tuple(key)
        if len(tags) != 2 or tags[0] == tags[1] or any(x not in index for x in tags):
            raise ValueError(f'invalid taxon pair {key!r}')
        pair = tuple(sorted(index[x] for x in tags))
        vals = tuple(sorted(rational(x) for x in values))
        if not vals or (allowed is not None and len(vals) not in allowed) or any(x <= 0 for x in vals):
            raise ValueError(f'invalid positive path multiset for {key!r}')
        if pair in table and table[pair] != vals:
            raise ValueError(f'conflicting observations for {key!r}')
        table[pair] = vals
    if len(table) != len(labels) * (len(labels) - 1) // 2:
        raise ValueError('a path multiset is required for every unordered taxon pair')
    return labels, table


def pair_key(x, y):
    return (x, y) if x < y else (y, x)


@dataclass(frozen=True)
class Sunlet:
    """Cyclically ordered taxa, their pendant lengths, and outgoing gap lengths."""
    order: tuple
    pendants: tuple
    gaps: tuple

    @property
    def circumference(self):
        return sum(self.gaps, Fraction(0))


def circumferences(n, delta):
    triples = list(combinations(range(min(n, 4)), 3))
    totals = []
    options = []
    for triple in triples:
        entries = [delta[pair] for pair in combinations(triple, 2)]
        total = sum(entries)
        totals.append(total)
        options.append({total, total - 2 * min(entries)})
    if n == 3:
        return options[0]
    if min(totals) == max(totals):
        return {totals[0]}
    return set.intersection(*options)


def folded(distance, circumference):
    return min(distance, circumference - distance)


@dataclass(frozen=True)
class Circle:
    """The positive gap following each label in a cyclic order."""
    order: tuple
    gaps: tuple

    @property
    def circumference(self):
        return sum(self.gaps, Fraction(0))

    @property
    def coordinates(self):
        positions, current = {}, Fraction(0)
        for x, gap in zip(self.order, self.gaps):
            positions[x] = current
            current += gap
        return positions

    def distances(self):
        positions, length = self.coordinates, self.circumference
        return {frozenset((x,y)): folded(abs(v-positions[y]), length)
                for i,(x,v) in enumerate(positions.items()) for y in self.order[i+1:]}


def scalar_pairs(labels, pairs, minimum_size, allow_zero):
    labels = tuple(labels)
    if len(labels) < minimum_size or len(set(labels)) != len(labels):
        raise ValueError(f'at least {minimum_size} distinct labels are required')
    index = {x: i for i,x in enumerate(labels)}
    table = {}
    for key, value in pairs.items():
        i,j = tuple(key)
        if i not in index or j not in index or i == j:
            raise ValueError(f'invalid taxon pair {key!r}')
        p = pair_key(index[i], index[j])
        w = rational(value)
        if w < 0 or (w == 0 and not allow_zero):
            raise ValueError('a pair measurement has an inadmissible sign')
        if p in table and table[p] != w:
            raise ValueError(f'conflicting pair measurements for {key!r}')
        table[p] = w
    if len(table) != len(labels)*(len(labels)-1)//2:
        raise ValueError('a measurement is required for each unordered pair')
    return labels, table


def candidate_circle(labels, delta, length):
    n = len(labels)
    if length <= 0 or any(gap >= length for gap in delta.values()):
        return None

    def arc(i, j):
        return (length - delta[pair_key(i, j)]) / 2 if i != j else Fraction(0)

    anchor = next((i for i in range(1,n) if 0 < 2*arc(0,i) < length), None)
    if anchor is None:
        return None
    landmark = arc(0, anchor)
    pos = [Fraction(0)]
    for i in range(1,n):
        d = arc(0,i)
        possibilities = {b for b in (d,length-d)
                         if folded(abs(b-landmark),length) == arc(i,anchor)}
        if len(possibilities) != 1:
            return None
        pos.append(possibilities.pop())
    if len(set(pos)) != n:
        return None
    if any(folded(abs(pos[i]-pos[j]),length) != arc(i,j) for i,j in delta):
        return None
    order = sorted(range(n),key=pos.__getitem__)
    gaps = tuple((pos[order[(r+1)%n]]-pos[i]) % length for r,i in enumerate(order))
    return Circle(tuple(labels[i] for i in order),gaps)


def circle_realizations(labels, contrasts):
    """All circles realizing the given nonnegative absolute arc-length differences."""
    labels, delta = scalar_pairs(labels, contrasts, 3, True)
    options = (candidate_circle(labels,delta,c) for c in sorted(circumferences(len(labels),delta)))
    return tuple(x for x in options if x is not None)


def reconstruct_circle(labels, contrasts):
    return unique(circle_realizations(labels, contrasts))


def sunlet_realizations(labels, pairs):
    """All weighted sunlets fitting the data, modulo rotations and reflections."""
    labels, table = read_pairs(labels, pairs, {2})
    sums = {pair: lo + hi for pair, (lo, hi) in table.items()}
    delta = {pair: hi - lo for pair, (lo, hi) in table.items()}
    n = len(labels)
    results = []
    for c in sorted(circumferences(n, delta)):
        circle = candidate_circle(range(n), delta, c)
        if circle is None:
            continue
        arms = []
        for i in range(n):
            j, k = [x for x in range(3) if x != i][:2]
            arms.append((sums[pair_key(i,j)]+sums[pair_key(i,k)]-sums[pair_key(j,k)]-c)/4)
        if min(arms) <= 0 or any(s != 2*(arms[i]+arms[j])+c for (i,j),s in sums.items()):
            continue
        results.append(Sunlet(tuple(labels[i] for i in circle.order),
                              tuple(arms[i] for i in circle.order), circle.gaps))
    return tuple(results)


def unique(realizations):
    if len(realizations) != 1:
        raise ValueError(f'expected one positive realization, found {len(realizations)}')
    return realizations[0]


def reconstruct_sunlet(labels, pairs):
    """Return the unique sunlet, or raise ValueError for ambiguity or inconsistency."""
    return unique(sunlet_realizations(labels, pairs))


@dataclass(frozen=True)
class Network:
    """Vertex i is taxon taxa[i]. Ports occur in cyclic order. Edges have exact lengths."""
    taxa: tuple
    ports: tuple
    edges: tuple


class Graph:
    def __init__(self, vertices):
        self.adj = [{} for _ in range(vertices)]

    def fresh(self):
        self.adj.append({})
        return len(self.adj) - 1

    def connect(self, u, v, w):
        if w <= 0 or u == v or v in self.adj[u]:
            raise ValueError('expected a new positive edge')
        self.adj[u][v] = self.adj[v][u] = w

    def tree_path(self, source, target):
        parents = {source: None}
        stack = [source]
        while stack:
            u = stack.pop()
            if u == target:
                vertices = []
                while u is not None:
                    vertices.append(u)
                    u = parents[u]
                return vertices[::-1]
            for v in self.adj[u]:
                if v not in parents:
                    parents[v] = u
                    stack.append(v)
        raise ValueError('the two attachment witnesses must belong to one tree')

    def attach_at(self, x, i, j, position, limb):
        path = self.tree_path(i, j)
        if position <= 0 or limb <= 0:
            raise ValueError('the augmented additive metric has a nonpositive branch')
        remaining = position
        for u, v in zip(path, path[1:]):
            w = self.adj[u][v]
            if remaining < w:
                z = self.fresh()
                del self.adj[u][v], self.adj[v][u]
                self.connect(u, z, remaining)
                self.connect(z, v, w - remaining)
                self.connect(z, x, limb)
                return
            if remaining == w:
                if v == j:
                    raise ValueError('a taxon or port is internal to an augmented tree')
                self.connect(v, x, limb)
                return
            remaining -= w
        raise ValueError('the inferred point falls beyond its witness path')

    def attach_metric_tree(self, ids, metric):
        # Peel a leaf, retaining a witness pair and its two attachment distances.
        retained = list(ids)
        removed = []
        while len(retained) > 2:
            x = retained.pop()
            limb, i, j = min(((metric[pair_key(x, i)] + metric[pair_key(x, j)] -
                               metric[pair_key(i, j)]) / 2, i, j)
                             for i, j in combinations(retained, 2))
            removed.append((x, i, j, metric[pair_key(i, x)] - limb, limb))
        i, j = retained
        self.connect(i, j, metric[pair_key(i, j)])
        for step in reversed(removed):
            self.attach_at(*step)

    def all_paths(self, n):
        found = {}
        for src in range(n):
            stack = [(src, 1 << src, Fraction(0))]
            while stack:
                v, seen, distance = stack.pop()
                if v < n and v != src:
                    if src < v:
                        found.setdefault((src, v), []).append(distance)
                    continue
                for to, w in self.adj[v].items():
                    if not seen & (1 << to):
                        stack.append((to, seen | (1 << to), distance + w))
        return {pair: tuple(sorted(ds)) for pair, ds in found.items()}


def reconstruct_metric_tree(labels, distances):
    """Return positive edges (u,v,length) of the reduced leaf-labelled additive tree.

    Vertex i is labels[i]. Higher-numbered vertices are unlabelled and may have
    any degree of at least three. Nonadditive observations raise ValueError.
    """
    labels, table = scalar_pairs(labels, distances, 2, False)
    n = len(labels)
    graph = Graph(n)
    graph.attach_metric_tree(range(n), table)
    if any((i<n and len(adj)!=1) or (i>=n and len(adj)<3) for i,adj in enumerate(graph.adj)):
        raise ValueError('the additive tree has an internal labelled or suppressible vertex')
    if graph.all_paths(n) != {p:(w,) for p,w in table.items()}:
        raise ValueError('the input is not the metric of a positive reduced tree')
    return tuple((u,v,w) for u,adj in enumerate(graph.adj) for v,w in adj.items() if u<v)


def port_groups(n, table):
    groups = []
    membership = {}
    for i in range(n):
        if i in membership:
            continue
        group = (i, *(j for j in range(i+1, n) if len(table[i, j]) == 1))
        if any(x in membership for x in group):
            raise ValueError('the single-path relation is not an equivalence relation')
        for x in group:
            membership[x] = len(groups)
        groups.append(group)
    for (i, j), observed in table.items():
        if (membership[i] == membership[j]) != (len(observed) == 1):
            raise ValueError('the single-path relation is not an equivalence relation')
    if len(groups) < 3:
        raise ValueError('a simple cycle must have at least three ports')
    return groups


def expanded_network(labels, table, groups, core):
    n = len(labels)
    by_rep = {g[0]: g for g in groups}
    ordered = [by_rep[r] for r in core.order]
    graph = Graph(n + len(ordered))
    ports = tuple(range(n, n + len(ordered)))
    for k, group in enumerate(ordered):
        port = ports[k]
        outside = (k+1) % len(ordered)
        y, py = core.order[outside], core.pendants[outside]
        local = {pair_key(x, z): table[pair_key(x, z)][0] for x, z in combinations(group, 2)}
        for x in group:
            lo, hi = table[pair_key(x, y)]
            dist = (lo + hi - core.circumference) / 2 - py
            if dist <= 0:
                raise ValueError('an inferred distance to the cycle is nonpositive')
            local[pair_key(x, port)] = dist
        graph.attach_metric_tree((port, *group), local)
    for k, port in enumerate(ports):
        graph.connect(port, ports[(k+1) % len(ports)], core.gaps[k])
    if any(len(vs) != (1 if i < n else 3) for i, vs in enumerate(graph.adj)):
        raise ValueError('the data require a nonbinary vertex')
    if graph.all_paths(n) != table:
        raise ValueError('the reconstructed graph disagrees with at least one path multiset')
    edges = tuple((u, v, w) for u, adj in enumerate(graph.adj) for v, w in adj.items() if u < v)
    return Network(labels, ports, edges)


def unicyclic_realizations(labels, pairs):
    """All positive unicyclic binary networks whose full path multisets match."""
    labels, table = read_pairs(labels, pairs, {1, 2})
    groups = port_groups(len(labels), table)
    reps = [g[0] for g in groups]
    restricted = {(i, j): table[i, j] for i, j in combinations(reps, 2)}
    results = []
    for core in sunlet_realizations(reps, restricted):
        try:
            results.append(expanded_network(labels, table, groups, core))
        except ValueError:
            # A three-port representative core may fail on an additional branch.
            continue
    return tuple(results)


def reconstruct_unicyclic(labels, pairs):
    """Return the unique positive binary network matching the observations."""
    return unique(unicyclic_realizations(labels, pairs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file', nargs='?', type=argparse.FileType('r'), default=sys.stdin)
    args = parser.parse_args()
    try:
        data = json.load(args.file)
        pairs = {}
        for a, b, ds in data['pairs']:
            key = frozenset((a, b))
            if key in pairs:
                raise ValueError('duplicate taxon pair in the input')
            pairs[key] = ds
        outputs = [{'taxa': x.taxa, 'ports': x.ports,
                    'edges': [(a,b,str(w)) for a,b,w in x.edges]}
                   for x in unicyclic_realizations(data['taxa'], pairs)]
        print(json.dumps({'realizations': outputs}, indent=2))
    except (ValueError, KeyError, TypeError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
