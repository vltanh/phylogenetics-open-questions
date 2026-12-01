#!/usr/bin/env python3
"""Exact bounded-state maximum parsimony distance by response profiles.

The min-fill heuristic is a convenience, not a certified FPT treewidth routine.
The theorem uses a supplied bounded-width decomposition and an agreement-forest
upper bound from a published constant-factor approximation. No kernel reduction
is performed. Python >=3.10, standard library only.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path


def adjacency(edges):
    out = {}
    for u, v in edges:
        if u == v:
            raise ValueError("self-loop")
        out.setdefault(u, set()).add(v)
        out.setdefault(v, set()).add(u)
    return out


def validate_tree(edges, leaves):
    edges = [tuple(e) for e in edges]
    if len({frozenset(e) for e in edges}) != len(edges):
        raise ValueError("duplicate edge")
    graph = adjacency(edges)
    leaf_list = list(leaves)
    leaves = set(leaf_list)
    if len(leaves) != len(leaf_list):
        raise ValueError("duplicate leaf label")
    if len(leaves) < 3 or not leaves <= graph.keys():
        raise ValueError("at least three labelled leaves required")
    if {v for v in graph if len(graph[v]) == 1} != leaves:
        raise ValueError("leaf set does not match labels")
    if any(len(graph[v]) != 3 for v in graph if v not in leaves):
        raise ValueError("the trees must be unrooted and binary")
    seen, todo = set(), [next(iter(graph))]
    while todo:
        v = todo.pop()
        if v not in seen:
            seen.add(v)
            todo.extend(graph[v] - seen)
    if len(seen) != len(graph) or len(edges) != len(graph) - 1:
        raise ValueError("input is not a tree")
    return graph


def fitch(edges, character):
    """Independent ordinary Fitch evaluation, after choosing an internal root."""
    graph = adjacency(edges)
    root = next(v for v in graph if v not in character)
    parent, order = {root: None}, [root]
    for v in order:
        for w in graph[v]:
            if w != parent[v]:
                parent[w] = v
                order.append(w)
    scores, states = {}, {}
    for v in reversed(order):
        if v in character:
            states[v], scores[v] = {character[v]}, 0
            continue
        children = [w for w in graph[v] if parent.get(w) == v]
        score = sum(scores[w] for w in children)
        # The chosen root has three children; make its last child the outgroup
        # of a temporary binary root. Sequential Fitch merges are valid here.
        current = states[children[0]]
        for w in children[1:]:
            meet = current & states[w]
            if meet:
                current = meet
            else:
                current = current | states[w]
                score += 1
        states[v], scores[v] = current, score
    return scores[root]


def _span(graph, block):
    block = set(block)
    if len(block) == 1:
        return block
    remaining = set(graph)
    degree = {v: len(graph[v]) for v in graph}
    todo = [v for v in graph if degree[v] <= 1 and v not in block]
    while todo:
        v = todo.pop()
        if v not in remaining:
            continue
        remaining.remove(v)
        for w in graph[v] & remaining:
            degree[w] -= 1
            if degree[w] <= 1 and w not in block:
                todo.append(w)
    return remaining


def _restricted_splits(graph, block):
    """Canonical unrooted restriction, including small blocks."""
    block = frozenset(block)
    if len(block) <= 3:
        return frozenset()
    spans = _span(graph, block)
    splits, visited_edges = set(), set()
    for u in spans:
        for v in graph[u] & spans:
            edge = frozenset((u, v))
            if edge in visited_edges:
                continue
            visited_edges.add(edge)
            seen, todo = {u}, [u]
            while todo:
                z = todo.pop()
                for w in (graph[z] & spans) - seen:
                    if {z, w} != {u, v}:
                        seen.add(w)
                        todo.append(w)
            side = block & seen
            other = block - side
            if len(side) >= 2 and len(other) >= 2:
                splits.add(frozenset((frozenset(side), frozenset(other))))
    return frozenset(splits)


def validate_agreement_forest(edges1, edges2, leaves, blocks):
    """Verify an ordinary unrooted AF; return the certified TBR upper bound."""
    g1, g2 = validate_tree(edges1, leaves), validate_tree(edges2, leaves)
    blocks = [frozenset(b) for b in blocks]
    if not blocks or any(not b for b in blocks):
        raise ValueError("empty agreement-forest block")
    if set().union(*blocks) != set(leaves) or sum(map(len, blocks)) != len(leaves):
        raise ValueError("agreement forest must partition the leaf set")
    used1, used2 = set(), set()
    for b in blocks:
        s1, s2 = _span(g1, b), _span(g2, b)
        if used1 & s1 or used2 & s2:
            raise ValueError("agreement-forest subtrees overlap")
        if _restricted_splits(g1, b) != _restricted_splits(g2, b):
            raise ValueError("agreement-forest restrictions disagree")
        used1 |= s1
        used2 |= s2
    return len(blocks) - 1


def display(edges1, edges2, leaves):
    """Return a disjoint labelled display graph and its signed cost factors."""
    leaves = set(leaves)
    v1, v2 = adjacency(edges1), adjacency(edges2)
    leaf_order = sorted(leaves, key=str)
    ids = {("x", x): i for i, x in enumerate(leaf_order)}
    for tag, graph in (("a", v1), ("b", v2)):
        for v in sorted(set(graph) - leaves, key=str):
            ids[(tag, v)] = len(ids)
    def code(tag, v):
        return ids[("x", v)] if v in leaves else ids[(tag, v)]
    factors = [(code("a", u), code("a", v), 1) for u, v in edges1]
    factors += [(code("b", u), code("b", v), -1) for u, v in edges2]
    # Min variables are exclusively the internal vertices of the first tree.
    mins = {code("a", v) for v in v1 if v not in leaves}
    graph = adjacency([(u, v) for u, v, _ in factors])
    return graph, factors, mins, {x: code("a", x) for x in leaves}


def min_fill_order(graph):
    graph = {v: set(neighbors) for v, neighbors in graph.items()}
    result = []
    while graph:
        def key(v):
            ns = sorted(graph[v])
            missing = sum(w not in graph[u] for i, u in enumerate(ns) for w in ns[i + 1:])
            return missing, len(ns), v
        v = min(graph, key=key)
        ns = graph[v]
        for u in ns:
            graph[u].update(ns - {u})
            graph[u].discard(v)
        del graph[v]
        result.append(v)
    return result


def elimination_bags(graph, order):
    """Verify an elimination-order certificate and derive a tree decomposition."""
    if len(order) != len(graph) or set(order) != set(graph):
        raise ValueError("elimination order is not a permutation of all vertices")
    rank = {v: i for i, v in enumerate(order)}
    work = {v: set(ns) for v, ns in graph.items()}
    bags, parent = {}, {}
    for v in order:
        ns = work[v]
        bags[v] = frozenset(ns | {v})
        parent[v] = min(ns, key=rank.get) if ns else None
        for u in ns:
            work[u].update(ns - {u})
            work[u].discard(v)
        del work[v]
    # Verify coverage and running intersection independently of the fill logic.
    for u, ns in graph.items():
        for v in ns:
            if not any(u in bag and v in bag for bag in bags.values()):
                raise AssertionError("uncovered display edge")
    for vertex in graph:
        containing = {i for i, bag in bags.items() if vertex in bag}
        root = max(containing, key=rank.get)
        if any(parent[i] not in containing for i in containing - {root}):
            raise AssertionError("running-intersection failure")
    return bags, parent


@dataclass(frozen=True)
class Record:
    offset: int
    trace: object = None


@dataclass
class Table:
    bag: tuple
    mins: tuple
    maxs: tuple
    # A key is one max-boundary coloring. A profile stores all min responses.
    rows: dict


class Engine:
    def __init__(self, q, mins):
        if not isinstance(q, int) or q < 1:
            raise ValueError("q must be a positive integer")
        self.q, self.min_vertices = q, set(mins)
        self.assignments = {}
        self.stats = {"max_records": 0, "max_profile_span": 0, "join_candidates": 0}

    def colors(self, variables):
        variables = tuple(variables)
        if variables not in self.assignments:
            self.assignments[variables] = list(product(range(self.q), repeat=len(variables)))
        return self.assignments[variables]

    def empty(self, bag=()):
        bag = tuple(sorted(bag))
        mins = tuple(v for v in bag if v in self.min_vertices)
        maxs = tuple(v for v in bag if v not in self.min_vertices)
        zero = (0,) * self.q ** len(mins)
        return Table(bag, mins, maxs, {b: {zero: Record(0)} for b in self.colors(maxs)})

    def add(self, rows, b, values, offset, trace):
        base = min(values)
        profile = tuple(v - base for v in values)
        rec = Record(offset + base, trace)
        entry = rows.setdefault(b, {})
        if profile not in entry or rec.offset > entry[profile].offset:
            entry[profile] = rec

    def audit(self, table):
        count = sum(map(len, table.rows.values()))
        self.stats["max_records"] = max(self.stats["max_records"], count)
        for rows in table.rows.values():
            for profile in rows:
                assert min(profile) == 0
                assert len(profile) == self.q ** len(table.mins)
                span = max(profile)
                # All original first-tree internal vertices have degree three.
                assert span <= 3 * len(table.mins)
                self.stats["max_profile_span"] = max(self.stats["max_profile_span"], span)
        return table

    def extend(self, table, bag):
        bag = tuple(sorted(bag))
        if not set(table.bag) <= set(bag):
            raise ValueError("extension must enlarge the bag")
        result = self.empty(bag)
        result.rows = {}
        mi = [result.mins.index(v) for v in table.mins]
        bi = [result.maxs.index(v) for v in table.maxs]
        old_a = {a: i for i, a in enumerate(self.colors(table.mins))}
        lookup = [old_a[tuple(a[j] for j in mi)] for a in self.colors(result.mins)]
        for b in self.colors(result.maxs):
            old_b = tuple(b[j] for j in bi)
            result.rows[b] = {
                tuple(profile[j] for j in lookup): rec for profile, rec in table.rows[old_b].items()
            }
        return self.audit(result)

    def join(self, left, right):
        assert left.bag == right.bag
        result = self.empty(left.bag)
        result.rows = {}
        for b, lrows in left.rows.items():
            for lp, lr in lrows.items():
                for rp, rr in right.rows[b].items():
                    self.stats["join_candidates"] += 1
                    self.add(result.rows, b, [u + v for u, v in zip(lp, rp)],
                             lr.offset + rr.offset, ("join", lr.trace, rr.trace))
        return self.audit(result)

    def factors(self, table, factors):
        result = self.empty(table.bag)
        result.rows = {}
        for b, rows in table.rows.items():
            max_colors = dict(zip(table.maxs, b))
            delta = []
            for a in self.colors(table.mins):
                colors = max_colors | dict(zip(table.mins, a))
                delta.append(sum(sign * (colors[u] != colors[v]) for u, v, sign in factors))
            for profile, rec in rows.items():
                self.add(result.rows, b, [v + d for v, d in zip(profile, delta)], rec.offset, rec.trace)
        return self.audit(result)

    def forget(self, table, v):
        result = self.empty(tuple(x for x in table.bag if x != v))
        result.rows = {}
        if v in self.min_vertices:
            i = table.mins.index(v)
            old_index = {a: j for j, a in enumerate(self.colors(table.mins))}
            groups = [[old_index[a[:i] + (c,) + a[i:]] for c in range(self.q)]
                      for a in self.colors(result.mins)]
            for b, rows in table.rows.items():
                for profile, rec in rows.items():
                    values = [min(profile[j] for j in group) for group in groups]
                    self.add(result.rows, b, values, rec.offset, rec.trace)
        else:
            i = table.maxs.index(v)
            for b, rows in table.rows.items():
                short = b[:i] + b[i + 1:]
                for profile, rec in rows.items():
                    self.add(result.rows, short, profile, rec.offset, ("set", v, b[i], rec.trace))
        return self.audit(result)


def recover(trace):
    colors, todo = {}, [trace]
    while todo:
        event = todo.pop()
        if event is None:
            continue
        if event[0] == "join":
            todo.extend(event[1:])
        else:
            _, v, c, old = event
            if v in colors and colors[v] != c:
                raise AssertionError("inconsistent traceback")
            colors[v] = c
            todo.append(old)
    return colors


def directed_distance(edges1, edges2, leaves, q, order=None):
    """max_chi score(T1,chi)-score(T2,chi), with at most q states."""
    validate_tree(edges1, leaves)
    validate_tree(edges2, leaves)
    graph, factors, mins, leaf_ids = display(edges1, edges2, leaves)
    order = list(order) if order is not None else min_fill_order(graph)
    bags, parent = elimination_bags(graph, order)
    rank = {v: i for i, v in enumerate(order)}
    children, local = {v: [] for v in graph}, {v: [] for v in graph}
    roots = []
    for v, p in parent.items():
        (roots if p is None else children[p]).append(v)
    for u, v, sign in factors:
        local[min((u, v), key=rank.get)].append((u, v, sign))
    engine, tables = Engine(q, mins), {}
    for v in order:
        table = engine.empty(bags[v])
        for child in children[v]:
            table = engine.join(table, engine.extend(tables.pop(child), bags[v]))
        table = engine.factors(table, local[v])
        tables[v] = engine.forget(table, v)
    result = engine.empty()
    for root in roots:
        result = engine.join(result, tables[root])
    rec = result.rows[()][(0,)]
    colors = recover(rec.trace)
    character = {x: colors[i] for x, i in leaf_ids.items()}
    s1, s2 = fitch(edges1, character), fitch(edges2, character)
    assert s1 - s2 == rec.offset
    return {"value": rec.offset, "character": character, "scores": [s1, s2],
            "q": q, "width": max(map(len, bags.values())) - 1,
            "order": order, "stats": engine.stats}


def bounded_distance(edges1, edges2, leaves, q, orders=None):
    forward = directed_distance(edges1, edges2, leaves, q, None if orders is None else orders[0])
    reverse = directed_distance(edges2, edges1, leaves, q, None if orders is None else orders[1])
    if forward["value"] >= reverse["value"]:
        return forward | {"higher_tree": 1}
    return reverse | {"higher_tree": 2}


def exact_distance(edges1, edges2, leaves, forest=None, orders=None):
    """Exact full distance. An AF is an independently checked upper certificate.

    Without an AF, q=n is complete but no parameter guarantee is promised for
    this fallback. A 3-approximation AF and bounded-width orders give the paper's
    FPT route; the code does not compute those classical subroutines itself.
    """
    validate_tree(edges1, leaves)
    validate_tree(edges2, leaves)
    if forest is None:
        q, upper = len(leaves), None
    else:
        upper = validate_agreement_forest(edges1, edges2, leaves, forest)
        q = max(1, min(len(leaves), 2 * upper))
    return bounded_distance(edges1, edges2, leaves, q, orders) | {"af_upper_bound": upper}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("instance", type=Path, help="JSON with tree1, tree2, leaves, optional forest/orders")
    ap.add_argument("--states", type=int, help="bounded-state distance, instead of unrestricted distance")
    args = ap.parse_args()
    data = json.loads(args.instance.read_text())
    t1, t2, leaves = data["tree1"], data["tree2"], data["leaves"]
    if args.states is None:
        result = exact_distance(t1, t2, leaves, data.get("forest"), data.get("orders"))
    else:
        result = bounded_distance(t1, t2, leaves, args.states, data.get("orders"))
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
