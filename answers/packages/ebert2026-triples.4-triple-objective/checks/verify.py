"""Exact finite checks of the one-anchor characterizations and the MaxSAT encoding."""

from functools import cache
from itertools import combinations, permutations, product
from random import Random

from encode import Encoding, anchor_dag, canonical, pair, rooted_anchor_optimum


def actual_displays(n, graph, anchored):
    children = {v: [] for v in range(graph["vertices"])}
    indegree = {v: 0 for v in children}
    for u, v in graph["edges"]:
        children[u].append(v)
        indegree[v] += 1
    assert sorted(x for x, num in indegree.items() if num == 0) == [graph["root"]]
    assert sorted(v for v, row in children.items() if not row) == list(range(n))
    assert all(len(row) != 1 or indegree[v] > 1 for v, row in children.items())

    open_nodes = set()

    @cache
    def below(v):
        assert v not in open_nodes
        open_nodes.add(v)
        result = {x for w in children[v] for x in below(w)}
        open_nodes.remove(v)
        return result | {v}

    lca = {}
    for p in combinations(range(n), 2):
        common = [v for v in children if set(p) <= below(v)]
        minima = [v for v in common if all(w == v or w not in below(v) for w in common)]
        if len(minima) == 1:
            lca[p] = minima[0]

    displayed = set()
    for x, y, z in permutations(range(n), 3):
        lower, upper = lca.get(pair(x, y)), lca.get(pair(x, z))
        if lower is None or upper is None or lower == upper or lower not in below(upper):
            continue
        if anchored or lca.get(pair(y, z)) == upper:
            displayed.add(canonical((x, y, z), anchored))
    return displayed


def anchor_checks():
    arcs = list(permutations(range(1, 5), 2))
    checks = 0
    for choices in product((False, True), repeat=len(arcs)):
        E = {e for e, selected in zip(arcs, choices) if selected}
        closure = set(E)
        for k in range(1, 5):
            closure |= {(i, j) for i, j in product(range(1, 5), repeat=2)
                        if (i, k) in closure and (k, j) in closure}
        if any(i == j for i, j in closure):
            for anchored in (False, True):
                try:
                    anchor_dag(5, E, anchored)
                except ValueError:
                    continue
                raise AssertionError("A cycle was accepted")
        else:
            root = actual_displays(5, anchor_dag(5, E, False), False)
            anchor = actual_displays(5, anchor_dag(5, E, True), True)
            assert {(i, j) for x, i, j in root if x == 0} == E
            assert {(i, j) for x, i, j in anchor if x == 0} == closure
        checks += 2
    return checks


def preferred_order_checks():
    random = Random(20261204)
    for m in range(2, 7):
        for _ in range(16):
            W = [[random.randrange(-4, 7) for _ in range(m)] for _ in range(m)]
            expected = max(
                sum(max(0, W[i][j]) for i, j in combinations(order, 2))
                for order in permutations(range(m))
            )
            found, arcs = rooted_anchor_optimum(W)
            assert expected == found == sum(W[i-1][j-1] for i, j in arcs)
            graph = anchor_dag(m + 1, arcs, False)
            assert {(i, j) for x, i, j in actual_displays(m+1, graph, False) if x == 0} == arcs


def sat(clauses, assigned=frozenset()):
    """A small independent DPLL search used only for the three-leaf tests."""
    while True:
        clauses = [tuple(x for x in c if -x not in assigned) for c in clauses
                   if not any(x in assigned for x in c)]
        if any(not c for c in clauses):
            return None
        unit = next((c[0] for c in clauses if len(c) == 1), None)
        if unit is None:
            break
        assigned = assigned | {unit}
    if not clauses:
        return {x for x in assigned if x > 0}
    x = min(clauses, key=len)[0]
    answer = sat(clauses, assigned | {x})
    return answer if answer is not None else sat(clauses, assigned | {-x})


def independent_clusters(n, anchored):
    ps = list(combinations(range(n), 2))
    options = []
    for p in ps:
        pm = (1 << p[0]) + (1 << p[1])
        options.append([0] + [mask for mask in range(1, 1 << n) if mask & pm == pm])
    sets = set()
    for masks in product(*options):
        cm = dict(zip(ps, masks))
        if any(cp and cq and cq >> p[0] & 1 and cq >> p[1] & 1 and cp & cq != cp
               for p, cp in cm.items() for cq in masks):
            continue
        signature = set()
        for x, y, z in permutations(range(n), 3):
            first, second, third = (cm[pair(i,j)] for i,j in ((x,y),(x,z),(y,z)))
            if first and first != second and first & second == first and (anchored or second == third):
                signature.add(canonical((x, y, z), anchored))
        sets.add(frozenset(signature))
    return sets


def encoding_checks():
    checks = 0
    for anchored in (False, True):
        n = 3
        all_triples = sorted({canonical(t, anchored) for t in permutations(range(n), 3)})
        expected = independent_clusters(n, anchored)
        m = len(all_triples)
        for cap in range(m + 1):
            e = Encoding(n, all_triples, all_triples, anchored)
            e.cap_forbidden(cap)
            for bits in product((False, True), repeat=m):
                signature = frozenset(t for t, b in zip(all_triples, bits) if b)
                pins = [(e.display[t] if t in signature else -e.display[t],) for t in all_triples]
                model = sat(e.hard + pins)
                assert (model is not None) == (len(signature) <= cap and signature in expected)
                if model is not None:
                    decoded = e.decode(model)
                    assert actual_displays(n, decoded, anchored) == signature
                checks += 1
    return checks


if __name__ == "__main__":
    print(f"{anchor_checks()} one-anchor display constructions and cycle rejections")
    preferred_order_checks()
    print("80 weighted DP results versus exhaustive vertex orders")
    print(f"{encoding_checks()} SAT display and budget checks against independent cluster enumeration")
