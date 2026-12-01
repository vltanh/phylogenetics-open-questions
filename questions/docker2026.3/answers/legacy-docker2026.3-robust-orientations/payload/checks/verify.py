#!/usr/bin/env python3
"""Independent exhaustive checks of subdivision, reversal budgets and bipolarity.

Only Python's standard library is required. The proof is the Lean development;
these checks compare literal graph orientations, never the Lean predicates.
"""
from itertools import combinations, product


def acyclic(vertices, edges, bits):
    outgoing = {v: [] for v in vertices}
    indegree = {v: 0 for v in vertices}
    for (u, v), reverse in zip(edges, bits):
        if reverse:
            u, v = v, u
        outgoing[u].append(v)
        indegree[v] += 1
    stack = [v for v in vertices if indegree[v] == 0]
    count = 0
    while stack:
        u = stack.pop()
        count += 1
        for v in outgoing[u]:
            indegree[v] -= 1
            if indegree[v] == 0:
                stack.append(v)
    return count == len(vertices)


def bipolar(vertices, edges, bits, s, t):
    incoming, outgoing = set(), set()
    for (u, v), reverse in zip(edges, bits):
        if reverse:
            u, v = v, u
        outgoing.add(u)
        incoming.add(v)
    return set(vertices) - incoming == {s} and set(vertices) - outgoing == {t}


def safe(vertices, edges, bits, budget, exact=False):
    sizes = [budget] if exact else range(min(budget, len(edges)) + 1)
    for k in sizes:
        for selected in combinations(range(len(edges)), k):
            changed = list(bits)
            for e in selected:
                changed[e] = not changed[e]
            if not acyclic(vertices, edges, changed):
                return False
    return True


def subdivide(vertices, edges, length):
    new_vertices = [('v', v) for v in vertices]
    new_edges = []
    for e, (u, v) in enumerate(edges):
        middle = [('p', e, i) for i in range(1, length)]
        new_vertices.extend(middle)
        path = [('v', u), *middle, ('v', v)]
        new_edges.extend(zip(path, path[1:]))
    return new_vertices, new_edges


def main():
    budgets = bipolar_cases = 0
    vertices = list(range(4))
    possible = list(combinations(vertices, 2))
    for m in range(5):
        for edges in combinations(possible, m):
            sv, se = subdivide(vertices, edges, 2)
            for bits in product([False, True], repeat=m):
                lifted = [b for b in bits for _ in range(2)]
                assert acyclic(vertices, edges, bits) == acyclic(sv, se, lifted)
                for budget in range(4):
                    assert safe(sv, se, lifted, budget) == safe(vertices, edges, bits, budget // 2)
                    budgets += 1
                if acyclic(vertices, edges, bits):
                    assert safe(sv, se, lifted, 2, exact=True) == safe(vertices, edges, bits, 1)
            for bits in product([False, True], repeat=len(se)):
                for s, t in product(vertices, repeat=2):
                    if s == t or not bipolar(sv, se, bits, ('v', s), ('v', t)):
                        continue
                    assert all(bits[2*e] == bits[2*e+1] for e in range(m))
                    base = bits[::2]
                    assert bipolar(vertices, edges, base, s, t)
                    bipolar_cases += 1

    # Exact and bounded robustness are not interchangeable on arbitrary graphs.
    triangle = [(0, 1), (1, 2), (0, 2)]
    bits = [False, False, False]
    assert safe([0, 1, 2], triangle, bits, 3, exact=True)
    assert not safe([0, 1, 2], triangle, bits, 3)
    # The reduction nevertheless works for the literal exactly-three-arcs question.
    sv, se = subdivide([0, 1, 2], triangle, 3)
    assert not safe(sv, se, [False] * 9, 3, exact=True)
    print(f'PASS: {budgets} reversal-budget comparisons; {bipolar_cases} bipolar orientations; exact-budget distinction.')


if __name__ == '__main__':
    main()
