"""Exact reference solver for the bounded-degree labelling of two ordered matchings."""
from itertools import combinations, product


def build(a, b, ka, kb):
    """A vertex (side, rank) takes a label (opposite rank or None, exceptional)."""
    if min(ka, kb) < 0:
        raise ValueError("budgets must be nonnegative")
    k = ka + kb
    words = a, b
    mates = a.mate(), b.mate()
    caps = ka, kb, k * (6*k + 1), k * (6*k + 1)
    dom = {}
    for s in (0, 1):
        source, target = words[s].letters, words[1-s].letters
        for i, x in enumerate(source):
            choices = [(u, mark) for u in range(max(0, i-k), min(i+k+1, len(target)))
                       if x == target[u] for mark in (False, True)]
            dom[s, i] = choices + [(None, True)]

    def edge(p, q):
        (s, i), (t, j) = p, q
        if s != t:
            return abs(i-j) <= k
        return abs(i-j) <= 2*k or mates[s].get(i) == j

    def allowed(p, q, left, right):
        (s, i), (t, j) = p, q
        (u, exceptional), (v, flagged) = left, right
        if s != t:
            return ((u == j) == (v == i) and
                    (exceptional or flagged or i + j == u + v))
        if u is None or v is None:
            return True
        if mates[s].get(i) == j and mates[1-s].get(u) != v:
            return False
        if abs(i-j) <= 2*k:
            if (i < j) != (u < v) or u == v:
                return False
            if not (exceptional or flagged or i + v == j + u):
                return False
        return True

    rules = {p: {} for p in dom}
    for p, q in combinations(dom, 2):
        if not edge(p, q):
            continue
        pairs = {(x, y) for x, y in product(dom[p], dom[q]) if allowed(p, q, x, y)}
        rules[p][q] = pairs
        rules[q][p] = {(y, x) for x, y in pairs}
        regular = [(x, y) for x, y in pairs if not (x[1] or y[1])]
        assert len(regular) == len({x for x, _ in regular}) == len({y for _, y in regular})
    for p in dom:
        assert len(dom[p]) <= 4*k+3 and len(rules[p]) <= 6*k+3
    return dom, rules, caps


def check_assignment(graph, assignment):
    dom, rules, caps = graph
    assert dom.keys() == assignment.keys()
    cost = [0]*4
    for p, a in assignment.items():
        u, mark = a
        assert a in dom[p]
        cost[p[0]] += u is None
        cost[p[0]+2] += mark
        assert all((a, assignment[q]) in rel for q, rel in rules[p].items())
    assert all(v <= c for v, c in zip(cost, caps))


def certificate(graph, pairs):
    """Encode an alignment, marking positions close to a gap in either word."""
    dom, _, caps = graph
    k = caps[0] + caps[1]
    links = {(side, p[side]): p[1-side] for p in pairs for side in (0, 1)}
    lost = [i for s, i in dom if (s, i) not in links]
    assignment = {p: (links.get(p), any(abs(p[1]-i) <= 3*k for i in lost)) for p in dom}
    check_assignment(graph, assignment)
    return assignment


def solve(a, b, ka, kb):
    """Solve the graph by backtracking with budget pruning and return the matched pairs."""
    graph = build(a, b, ka, kb)
    dom, rules, caps = graph
    n = len(a.letters)
    chosen = {}

    def search(free, budget):
        if not free:
            return True
        lower = [0]*2
        for (side, _), labels in free.items():
            if not labels:
                return False
            lower[side] += all(x is None for x, _ in labels)
        if any(v > c for v, c in zip(lower, budget)):
            return False
        p = min(free, key=lambda v: (len(free[v]), -len(rules[v]), v[1]))
        for label in free[p]:
            nxt = list(budget)
            nxt[p[0]] -= label[0] is None
            if min(nxt) < 0:
                continue
            updated = free.copy()
            del updated[p]
            for q, rel in rules[p].items():
                if q in updated:
                    updated[q] = [y for y in updated[q] if (label, y) in rel]
                    if not updated[q]:
                        break
            else:
                chosen[p] = label
                if search(updated, nxt):
                    return True
                del chosen[p]
        return False

    # Project out flags during search. Every solution of the hard constraints
    # has the canonical marking, which we construct and check on the full graph.
    free = {p: [z for z in choices if z[1]] for p, choices in dom.items()}
    if not search(free, caps[:2]):
        return None
    pairs = [(i, chosen[0, i][0]) for i in range(n) if chosen[0, i][0] is not None]
    certificate(graph, pairs)
    return pairs
