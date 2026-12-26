#!/usr/bin/env python3
"""Exhaustive checks of leaf-card inverses, placements and stub pairings."""
from collections import Counter
from itertools import combinations
from math import prod
import json


def edge(u, v):
    return (u, v) if u <= v else (v, u)


class Graph:
    def __init__(self, vertices, edges):
        self.vertices = frozenset(vertices)
        self.edges = Counter(edge(*e) for e in edges)
        assert all(u in self.vertices and v in self.vertices for u, v in self.edges)

    def copy(self):
        return Graph(self.vertices, self.edges.elements())

    def neighbours(self, v):
        out = Counter()
        for (a, b), count in self.edges.items():
            if a == v:
                out[b] += count
            if b == v:
                out[a] += count
        return out

    def degree(self, v):
        return sum(self.neighbours(v).values())

    def simple(self):
        return all(a != b and count == 1 for (a, b), count in self.edges.items())

    def __eq__(self, other):
        return self.vertices == other.vertices and self.edges == other.edges


def insert(g, e, parent, leaf):
    assert parent not in g.vertices and leaf not in g.vertices and parent != leaf
    a, b = e
    assert g.edges[edge(a, b)] == 1 and a != b
    es = g.edges.copy()
    es.subtract([edge(a, b)])
    es += Counter([edge(a, parent), edge(b, parent), edge(parent, leaf)])
    return Graph(g.vertices | {parent, leaf}, es.elements())


def attach(g, parent, leaf):
    assert parent in g.vertices and leaf not in g.vertices
    return Graph(g.vertices | {leaf}, list(g.edges.elements()) + [edge(parent, leaf)])


def delete_leaf(g, leaf):
    """Raw suppression retains parallel-edge multiplicity."""
    ns = g.neighbours(leaf)
    assert sum(ns.values()) == 1
    parent = next(iter(ns))
    es = g.edges.copy()
    es.subtract([edge(leaf, parent)])
    es += Counter()
    vs = set(g.vertices) - {leaf}
    remaining = list((g.neighbours(parent) - Counter({leaf: 1})).elements())
    if len(remaining) == 2:
        a, b = remaining
        es.subtract([edge(parent, a), edge(parent, b)])
        es += Counter([edge(a, b)])
        vs.remove(parent)
    return Graph(vs, es.elements())


def isomorphisms(g, h, labels=(), stop=None):
    """Exact multiplicity-preserving backtracking with fixed leaf labels."""
    if len(g.vertices) != len(h.vertices) or sum(g.edges.values()) != sum(h.edges.values()):
        return []
    labels = set(labels)
    if not labels <= g.vertices & h.vertices:
        return []
    dg = {v: g.degree(v) for v in g.vertices}
    dh = {v: h.degree(v) for v in h.vertices}
    if Counter(dg.values()) != Counter(dh.values()):
        return []
    candidates = {
        v: ({v} if v in labels else {w for w in h.vertices - labels if dh[w] == dg[v]})
        for v in g.vertices
    }
    result = []
    mapping = {}
    used = set()

    def feasible(v, w):
        return (
            g.edges[edge(v, v)] == h.edges[edge(w, w)]
            and all(g.edges[edge(v, u)] == h.edges[edge(w, z)] for u, z in mapping.items())
        )

    def search():
        if len(mapping) == len(g.vertices):
            result.append(mapping.copy())
            return stop is not None and len(result) >= stop
        options = {
            v: [w for w in candidates[v] - used if feasible(v, w)]
            for v in g.vertices - mapping.keys()
        }
        v = min(options, key=lambda x: (len(options[x]), -sum(u in mapping for u in g.neighbours(x)), x))
        for w in options[v]:
            mapping[v] = w
            used.add(w)
            if search():
                return True
            used.remove(w)
            del mapping[v]
        return False

    search()
    return result


def isomorphic(g, h, labels):
    return bool(isomorphisms(g, h, labels, stop=1))


def frucht():
    es = [edge(v, (v + 1) % 12) for v in range(12)]
    es += [(0, 7), (1, 11), (2, 10), (3, 5), (4, 9), (6, 8)]
    return Graph(range(12), es)


def completions(card, leaf):
    parent = max(card.vertices | {leaf}) + 1
    for e in sorted(card.edges):
        if e[0] != e[1] and card.edges[e] == 1:
            yield "binary", insert(card, e, parent, leaf)
    for v in sorted(card.vertices):
        if card.degree(v) == 3:
            yield "degree-four", attach(card, v, leaf)


def graph_checks():
    core = frucht()
    assert core.simple() and all(core.degree(v) == 3 for v in core.vertices)
    assert len(isomorphisms(core, core, stop=2)) == 1
    # Directly verify the 3-vertex-connectivity condition on this concrete core.
    for k in range(3):
        for removed in combinations(core.vertices, k):
            allowed = set(core.vertices) - set(removed)
            reached = {next(iter(allowed))}
            todo = list(reached)
            while todo:
                for v in core.neighbours(todo.pop()):
                    if v in allowed - reached:
                        reached.add(v)
                        todo.append(v)
            assert reached == allowed

    marks = sorted(core.edges)[:5]
    labels = list(range(100, 105))
    host = core
    for i, (label, e) in enumerate(zip(labels, marks)):
        host = insert(host, e, 200 + i, label)
    total_candidates = 0
    for x, y in combinations(labels, 2):
        a, b = delete_leaf(host, x), delete_leaf(host, y)
        c = delete_leaf(a, y)
        assert c == delete_leaf(b, x)
        assert len(isomorphisms(c, c, set(labels) - {x, y}, stop=2)) == 1
        compatible = []
        for kind, candidate in completions(a, x):
            total_candidates += 1
            if isomorphic(delete_leaf(candidate, y), b, set(labels) - {y}):
                compatible.append((kind, candidate))
                assert isomorphic(candidate, host, labels)
        assert compatible and {k for k, _ in compatible} == {"binary"}

    spare = next(e for e in sorted(core.edges) if e not in marks)
    for x in labels:
        card = delete_leaf(host, x)
        original_parent = next(iter(host.neighbours(x)))
        alternative = insert(card, spare, original_parent, x)
        assert alternative.vertices == host.vertices
        assert delete_leaf(alternative, x) == card
        assert not isomorphic(host, alternative, labels)

    # For a collision, enumerate every inverse of the first card,
    # including direct attachments, and quotient compatible completions.
    base = core
    for i, label in enumerate(labels[:3]):
        base = insert(base, marks[i], 300 + i, label)
    collision_edge = marks[3]
    x, y = 500, 501
    a = insert(base, collision_edge, 600, y)
    b = insert(base, collision_edge, 601, x)
    classes = []
    modes = Counter()
    fixed = labels[:3] + [x, y]
    for mode, candidate in completions(a, x):
        if not isomorphic(delete_leaf(candidate, y), b, labels[:3] + [x]):
            continue
        if not any(isomorphic(candidate, seen, fixed) for seen in classes):
            classes.append(candidate)
            modes[mode] += 1
    assert len(classes) == 4 and modes == {"binary": 3, "degree-four": 1}

    # Triangle suppression must create multiplicity two, not a simple edge.
    triangle = Graph(range(4), [(0, 1), (1, 2), (0, 2), (0, 3)])
    triangle_card = delete_leaf(triangle, 3)
    assert triangle_card.edges[(1, 2)] == 2 and not triangle_card.simple()
    return {"rigid_core_vertices": 12, "leaf_pairs": 10,
            "all_inverse_candidates_tested": total_candidates,
            "single_card_alternatives": 5, "collision_classes": dict(modes),
            "parallel_suppression_retained": True}


def pairings(items):
    if not items:
        yield {}
        return
    a = items[0]
    for j in range(1, len(items)):
        b = items[j]
        for rest in pairings(items[1:j] + items[j + 1:]):
            yield {a: b, b: a, **rest}


def original_stubs(q, ell):
    return [(0, i, 0) for i in range(ell)] + [(1, v, s) for v in range(q) for s in range(3)]


def reduce_original(p, q, ell):
    parents, pendant = [], []
    for i in range(ell):
        mate = p[(0, i, 0)]
        if mate[0] != 1:
            return None
        parents.append(mate[1])
        pendant.append(mate[2])
    if len(set(parents)) != ell:
        return None
    parent_set = set(parents)
    for v in parents:
        for s in range(3):
            w = p[(1, v, s)]
            if w[0] == 1 and w[1] in parent_set:
                return None
    free = [v for v in range(q) if v not in parent_set]
    canonical = {v: i for i, v in enumerate(free)}
    raw_core = {(1, v, s) for v in free for s in range(3)}
    reduced = {}
    marks = []
    for i in range(ell):
        remaining = [s for s in range(3) if s != pendant[i]]
        ends = [p[(1, parents[i], s)] for s in remaining]
        assert all(t in raw_core for t in ends)
        a, b = ends
        reduced[a], reduced[b] = b, a
        marks.append(tuple((canonical[t[1]], t[2]) for t in ends))
    for t in raw_core:
        if p[t] in raw_core:
            reduced[t] = p[t]
    assert set(reduced) == raw_core
    canon = {(canonical[t[1]], t[2]): (canonical[u[1]], u[2]) for t, u in reduced.items()}
    assert all(canon[canon[t]] == t and canon[t] != t for t in canon)
    return tuple(parents), tuple(pendant), canon, tuple(marks)


def expand_original(data, q, ell):
    parents, pendant, reduced, marks = data
    free = [v for v in range(q) if v not in set(parents)]
    def lift(t):
        return (1, free[t[0]], t[1])
    p = {lift(t): lift(u) for t, u in reduced.items()}
    for i in range(ell):
        leaf, foot = (0, i, 0), (1, parents[i], pendant[i])
        p[leaf], p[foot] = foot, leaf
        remaining = [s for s in range(3) if s != pendant[i]]
        for s, end in zip(remaining, marks[i]):
            port, endpoint = (1, parents[i], s), lift(end)
            p[port], p[endpoint] = endpoint, port
    return p


def descending(a, k):
    return prod(range(a - k + 1, a + 1)) if a >= k else 0


def pairing_count(n):
    assert n % 2 == 0
    return prod(range(1, n, 2))


def pairing_checks(q, ell):
    total, regular = 0, 0
    fibres = Counter()
    marking_fibres = Counter()
    for p in pairings(original_stubs(q, ell)):
        total += 1
        data = reduce_original(p, q, ell)
        if data is None:
            continue
        regular += 1
        assert expand_original(data, q, ell) == p
        assert reduce_original(expand_original(data, q, ell), q, ell) == data
        parents, pendant, reduced, marks = data
        key = tuple(sorted(reduced.items()))
        fibres[key] += 1
        marking_fibres[(key, marks)] += 1
        assert len({frozenset(e) for e in marks}) == ell
    m = q - ell
    expected_fibre = descending(q, ell) * 3 ** ell * descending(3 * m // 2, ell) * 2 ** ell
    expected = expected_fibre * pairing_count(3 * m)
    assert total == pairing_count(3 * q + ell)
    assert regular == expected
    assert len(fibres) == pairing_count(3 * m)
    assert set(fibres.values()) == {expected_fibre}
    assert set(marking_fibres.values()) == {descending(q, ell) * 3 ** ell}
    return {"internal_vertices": q, "leaves": ell, "total_pairings": total,
            "regular_pairings": regular, "core_pairings": len(fibres),
            "constant_reduction_fibre": expected_fibre,
            "round_trips": regular, "marked_fibres_uniform": True}


def list_checks():
    from fractions import Fraction
    from itertools import combinations_with_replacement
    from math import comb, factorial

    core = frucht()
    e, f = sorted(core.edges)[:2]
    labels = (101, 102, 103, 104, 105)
    def make(order):
        g = core
        for (a, b), seq in [(e, order[:3]), (f, order[3:])]:
            for x in seq:
                g = insert(g, edge(a, b), x + 100, x)
                a = x + 100
        return g

    g = make(labels)
    for x, y in combinations(labels, 2):
        a, b = delete_leaf(g, x), delete_leaf(g, y)
        if g.edges[edge(x + 100, y + 100)]:
            order = [y if z == x else x if z == y else z for z in labels]
            h = make(order)
            assert g.vertices == h.vertices and not isomorphic(g, h, labels)
            assert a == delete_leaf(h, x) and b == delete_leaf(h, y)
        else:
            compatible = [h for _, h in completions(a, x)
                          if isomorphic(delete_leaf(h, y), b, set(labels) - {y})]
            assert compatible and all(isomorphic(g, h, labels) for h in compatible)

    for n in range(1, 12):
        m, M = 2*n, 3*n
        for ell in range(1, M+1):
            q = m + ell
            ratio = Fraction(pairing_count(3*m) * descending(M, ell) * factorial(q) * 6**ell,
                             pairing_count(3*q + ell) * factorial(m))
            assert ratio == prod(Fraction(6*(2*n+i+1)*(3*n-i), (6*n+4*i+1)*(6*n+4*i+3))
                                 for i in range(ell))
    for M in range(2, 9):
        for ell in range(3, 10):
            lists = list(combinations_with_replacement(range(M), ell))
            assert len(lists) * factorial(ell) == descending(M+ell-1, ell)
            assert sum(0 in t for t in lists) * (M+ell-1) == ell * len(lists)
            assert sum(bool(set(t) & {0, 1}) for t in lists) * (M+ell-1) <= 2*ell*len(lists)
            assert (M+ell-1 + comb(ell, 2))**2 >= M * ell**2
    return {"separated_completions": True, "adjacent_ambiguity": True,
            "correction_identity": True, "occupancy_bound": True}


if __name__ == "__main__":
    result = {"lists": list_checks(), "graphs": graph_checks(), "pairings": [pairing_checks(3, 1), pairing_checks(4, 2)]}
    print(json.dumps(result, indent=2, sort_keys=True))
