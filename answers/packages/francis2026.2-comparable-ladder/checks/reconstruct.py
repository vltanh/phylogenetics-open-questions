"""Triple recognition and reconstruction in the class allowing comparable near-siblings."""

import argparse
from itertools import combinations, permutations
import json
from pathlib import Path


def parents_of(graph):
    parents = {v: set() for v in graph}
    for v, children in graph.items():
        for w in children:
            parents[w].add(v)
    return parents


def triple(a, b, c):
    return min(a, b), max(a, b), c


def bottom_up(graph):
    incoming = parents_of(graph)
    waiting = {v: len(children) for v, children in graph.items()}
    ready = [v for v, degree in waiting.items() if degree == 0]
    order = []
    while ready:
        v = ready.pop()
        order.append(v)
        for p in incoming[v]:
            waiting[p] -= 1
            if waiting[p] == 0:
                ready.append(p)
    return order


def reachability(graph, order):
    reach = {}
    for v in order:
        reach[v] = graph[v].union(*(reach[w] for w in graph[v]))
    return reach


def is_normal(graph):
    parents = parents_of(graph)
    order = bottom_up(graph)
    if len(order) != len(graph):
        return False
    roots = [v for v in graph if not parents[v]]
    if len(roots) != 1 or len(graph[roots[0]]) != 2:
        return False
    if any((len(ps), len(graph[v])) not in {(1, 0), (1, 2), (2, 1)}
           for v, ps in parents.items() if v != roots[0]):
        return False
    retics = {v for v in graph if len(parents[v]) == 2}
    if any(children and children <= retics for children in graph.values()):
        return False
    reach = reachability(graph, order)
    # Every non-tree shortcut must have its head at a reticulation.
    for v in retics:
        a, b = parents[v]
        if a in reach[b] or b in reach[a]:
            return False
    return True


def near_status(graph):
    parents = parents_of(graph)
    retics = {v for v in graph if len(parents[v]) == 2}
    if len(retics) < 2:
        return False, False, False
    reach = reachability(graph, bottom_up(graph))
    stack = any(y in retics for r in retics for c in graph[r] for y in graph[c])
    comparable = False
    noncomparable = False
    for p, children in graph.items():
        if len(parents[p]) != 1:
            continue
        for v in children & retics:
            for c in children - retics:
                for w in graph[c] & retics:
                    if w in reach[v] or v in reach[w]:
                        comparable = True
                    else:
                        noncomparable = True
    return comparable, noncomparable, stack


def lift(graph, a, b, donor):
    """Reverse a normal cherry or reticulated cherry reduction."""
    result = {v: children.copy() for v, children in graph.items()}
    parent_a, = (p for p, children in graph.items() if a in children)
    inner = min(result) - 1
    result[parent_a].remove(a)
    result[parent_a].add(inner)
    result[b] = set()
    if donor is None:
        result[inner] = {a, b}
    else:
        u, v = donor
        assert (u, v) != (parent_a, a)
        result[u].remove(v)
        result[u].add(inner - 1)
        result[inner] = {a, inner - 2}
        result[inner - 1] = {v, inner - 2}
        result[inner - 2] = {b}
    return result


def candidates(labels, triples):
    """Identify the visibility set and test one representative in (W4)."""
    def row(x, y, z):
        return triple(x, y, z) in triples

    for a, b in permutations(sorted(labels), 2):
        other = labels - {a, b}
        if not all(row(a, b, x) for x in other):
            continue
        possible = {x for x in other if not row(a, x, b)}
        W = {c for c in possible
             if all(x == c or not row(b, x, c) for x in possible)}
        if not W:
            continue
        outside = other - W
        if any(not row(b, c, x) for c in W for x in outside | {a}):
            continue
        if any(row(b, c, d) for c, d in permutations(W, 2)):
            continue
        if any(row(c, x, a) != row(b, x, a) for c in W for x in outside):
            continue
        probe = min(W)
        if any(row(b, x, y) and not row(a, x, y) and not row(probe, x, y)
               for x, y in permutations(outside, 2)):
            continue
        if any(all(row(a, c, y) for y in outside)
               and any(row(a, x, b) or row(a, x, c) for x in outside) for c in W):
            continue
        yield a, b, frozenset(W)


def cherries(labels, triples):
    for a, b in combinations(sorted(labels), 2):
        if all(triple(a, x, b) not in triples and triple(b, x, a) not in triples
               for x in labels - {a, b}):
            yield a, b


def visibility(graph, parents, v):
    root, = (x for x in graph if not parents[x])
    pending = [root]
    seen = set()
    while pending:
        w = pending.pop()
        if w != v and w not in seen:
            seen.add(w)
            pending.extend(graph[w])
    return frozenset(x for x in graph if not graph[x] and x not in seen)


def eligible(graph):
    return is_normal(graph) and not any(near_status(graph)[1:])


def displayed_by_paths(graph):
    """Evaluate the disjoint path recurrence in topological coordinates."""
    order = list(reversed(bottom_up(graph)))
    rank = {v: i for i, v in enumerate(order)}
    parents = parents_of(graph)
    preds = [tuple(rank[p] for p in parents[v]) for v in order]
    dominates = []
    for i, incoming in enumerate(preds):
        mandatory = set.intersection(*(dominates[p] for p in incoming)) if incoming else set()
        dominates.append(mandatory | {i})

    size = len(order)
    table = [[bytearray(size) for _ in order] for _ in order]
    for x in range(size):
        for y in range(x, size):
            row = table[x][y]
            for z in range(size):
                if z == x or z == y:
                    continue
                if x == y:
                    row[z] = x not in dominates[z]
                elif y < z:
                    row[z] = any(row[p] for p in preds[z])
                else:
                    row[z] = any(table[min(x, p)][max(x, p)][z] for p in preds[y])

    leaves = [i for i, v in enumerate(order) if not graph[v]]
    return frozenset(triple(order[x], order[y], order[z])
                     for x, y in combinations(leaves, 2) for z in leaves
                     if table[x][y][z])


def solve(labels, rows):
    """Use distinct nonnegative integer labels. A failed test raises ValueError."""
    if not labels or any(type(x) is not int or x < 0 for x in labels):
        raise ValueError("Provide a nonempty set of nonnegative integer labels")
    labels = set(labels)
    triples = frozenset(triple(x, y, z) for x, y, z in rows)
    if any(any(type(x) is not int for x in row) or len(set(row)) != 3
           or not set(row) <= labels for row in triples):
        raise ValueError("Each row must use distinct taxa from the input")
    if len(labels) == 1:
        return {next(iter(labels)): set()}
    pending, current, table = [], set(labels), triples
    while len(current) > 2:
        pair = next(cherries(current, table), None)
        if pair is not None:
            a, b = pair
            W = None
        else:
            action = next(candidates(current, table), None)
            if action is None:
                raise ValueError("No reducible cherry")
            a, b, W = action
        pending.append((a, b, W))
        table = frozenset(row for row in table if b not in row)
        current.remove(b)
    graph = {-1: current, **{a: set() for a in current}}
    for a, b, W in reversed(pending):
        donor = None
        if W is not None:
            parents = parents_of(graph)
            heads = [v for v in graph if len(parents[v]) == 1 and v != a
                     and all(len(parents[u]) == 1 for u in graph[v])
                     and visibility(graph, parents, v) == W]
            if len(heads) != 1:
                raise ValueError("Missing or ambiguous attachment head")
            v, = heads
            donor = next(iter(parents[v])), v
        graph = lift(graph, a, b, donor)
        if not eligible(graph):
            raise ValueError("Ineligible reconstruction")
    if triples != displayed_by_paths(graph):
        raise ValueError("Reconstruction does not display exactly the supplied triples")
    return graph


def reconstruct(data):
    if not isinstance(data, dict) or set(data) != {"labels", "triples"}:
        raise ValueError("Expected labels and triples")
    labels, rows = data["labels"], data["triples"]
    if not isinstance(labels, list) or not isinstance(rows, list):
        raise ValueError("Expected arrays of labels and triples")
    if any(type(v) is not int for v in labels) or len(set(labels)) != len(labels):
        raise ValueError("Use distinct integer labels")
    if any(not isinstance(r, list) or len(r) != 3 or any(type(v) is not int for v in r)
           for r in rows):
        raise ValueError("Each row has three integer labels")
    graph = solve(labels, rows)
    root, = (v for v, parents in parents_of(graph).items() if not parents)
    return {"root": root, "edges": [[x, y] for x in sorted(graph) for y in sorted(graph[x])]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(reconstruct(json.loads(args.input.read_text()))))
    except ValueError as error:
        parser.error(str(error))
