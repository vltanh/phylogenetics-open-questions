"""Independent finite checks of the constructions, displays, and restrictions."""

from itertools import combinations, product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from networks import Graph, graft, optimum, subsets
from topological import bounded, matching, offset, routing
from literal import frame, reduction


def topology():
    scores = {}
    for triples in (set(), {(0, 0, 0)}):
        for short in (False, True):
            left, right, _ = routing(1, triples, short)
            score = optimum(left, right)
            assert score == (22 if short else offset(1, triples)) + len(triples)
            scores[f"short={short},m={len(triples)}"] = score

    q = 2
    routes = 0
    for family in subsets(product(range(q), repeat=3)):
        if not bounded(q, family):
            continue
        assert 11*(q+1) <= offset(q, family) <= 31*q
        for short in (False, True):
            left, right, route = routing(q, family, short)
            for chosen in subsets(family):
                if matching(chosen):
                    keep, choices = route(chosen)
                    assert len(keep) == (11*(q+1) if short else offset(q, family)) + len(chosen)
                    assert left.displayed(keep, {}) == right.displayed(keep, choices)
                    routes += 1
    return {"scores": scores, "q2_routes": routes}


def tree(labels):
    graph = Graph()
    graph.root = graph.comb([graph.leaf(i) for i in labels])
    return graph


def gall():
    graph = Graph()
    graph.root = "r"
    for x, y in [("r", "l"), ("r", "u"), ("l", graph.leaf(0)), ("u", graph.leaf(1)),
                 ("l", "h"), ("u", "h"), ("h", graph.leaf(2))]:
        graph.arc(x, y)
    graph.validate()
    return graph


def triangle():
    graph = Graph()
    graph.root = "r"
    for x, y in [("r", "x"), ("r", "h"), ("x", "h"),
                 ("x", graph.leaf(0)), ("h", graph.leaf(1))]:
        graph.arc(x, y)
    graph.validate()
    return graph


def products():
    pairs = [(tree([0, 1, 2]), tree([2, 0, 1])), (tree([2, 0, 1]), gall()),
             (gall(), tree([1, 2, 0])), (gall(), gall()),
             (tree([3]), triangle()), (triangle(), tree([1, 2])),
             (tree([0]), tree([0]))]
    for (a, b), (c, d) in product(pairs, repeat=2):
        assert optimum(graft(a, c), graft(b, d)) == optimum(a, b) * optimum(c, d)
    cherry = tree([0, 1])
    tri = triangle()
    assert optimum(cherry, tri) == 2
    for backward in (True, False):
        edges = tri.restriction({0, 1}, backward)
        assert not any({("leaf", 0), ("leaf", 1)} <= row for row in edges.values())
    return {"product_examples": len(pairs)**2, "cherry_display": 2, "cherry_literal": 1}


def nearby(incoming, v, limit):
    seen = {v}
    todo = [v]
    for _ in range(limit):
        layer = {x for u in todo for x in incoming[u]} - seen
        if not layer:
            break
        seen |= layer
        todo = layer
    return seen


def includes(restricted, witness):
    return all(x in restricted and set(row) <= restricted[x]
               for x, row in witness.children.items())


def independent(vertices, edges):
    return not any(x in vertices and y in vertices for x, y in edges)


def restriction_check(left, right, relation, keep):
    size = len(left.labels)-1
    a = left.restriction(keep)
    b = right.restriction(keep)
    assert a == left.restriction(keep, True) and b == right.restriction(keep, True)
    incoming = {x: [] for x in b}
    for x, row in b.items():
        for y in row:
            incoming[y].append(x)
    boundary = {i: nearby(incoming, ("leaf", i), len(a)) for i in keep if i != size}
    assert all(not (boundary[i] & boundary[j]) for i, j in relation if i in keep and j in keep)
    if size in keep and independent(keep, relation):
        witness = frame(size, keep)
        assert includes(a, witness) and includes(b, witness)


def strict():
    restrictions = 0
    for n in (1, 2, 3):
        for edges in subsets(combinations(range(n), 2)):
            a, b, clones, relation = reduction(n, edges)
            m = len(clones)
            assert len(a.children) == 6*m+1
            assert all(i != j and (j, i) in relation for i, j in relation)
            alpha = max(len(s) for s in subsets(range(n)) if independent(s, edges))
            largest = 0
            for chosen in subsets(range(m)):
                if independent(chosen, relation):
                    largest = max(largest, len(chosen))
                    for bit in (0, 1):
                        project = {clones[i][0] for i in chosen if clones[i][2] == bit}
                        assert len(project) == sum(clones[i][2] == bit for i in chosen)
                        assert independent(project, edges)
            assert largest == 2*alpha
            if n < 3:
                cases = (s for s in subsets(range(m+1)) if s)
            else:
                optimum_set = max((s for s in subsets(range(n)) if independent(s, edges)), key=len)
                keep = {i for i, (x, u, v) in enumerate(clones) if u == v and x in optimum_set}
                cases = [set(range(m+1)), keep | {m}]
            for keep in cases:
                restriction_check(a, b, relation, keep)
                restrictions += 1
    return {"restrictions": restrictions}


def results():
    return {"topological": topology(), "grafting": products(), "literal": strict()}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization so checks are active")
    data = results()
    print(json.dumps(data, indent=2))
    assert data == json.loads(Path(__file__).with_name("results.json").read_text())
