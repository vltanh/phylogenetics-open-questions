"""Independent exact-rational graph, Markov and graft checks. Includes the distance and placement tests."""

from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from check_distances import main as check_distances
from check_order import main as check_order

CYCLE = [(4, 5), (4, 6), (5, 0), (5, 7), (7, 1), (7, 8), (6, 2), (6, 8), (8, 3)]
TRIANGLE = [(4, 5), (4, 6), (5, 1), (6, 2), (5, 7), (6, 7), (7, 8), (8, 0), (8, 3)]
PAIRS = list(combinations(range(4), 2))


def neighbors(edges):
    A = defaultdict(list)
    for i, (u, v) in enumerate(edges):
        A[u].append((v, i))
        A[v].append((u, i))
    return A


def path(edges, s, t):
    A = neighbors(edges)
    parent = {s: None}
    todo = deque([s])
    while todo:
        u = todo.popleft()
        for v, e in A[u]:
            if v not in parent:
                parent[v] = (u, e)
                todo.append(v)
    assert t in parent
    ans = []
    while t != s:
        t, e = parent[t]
        ans.append(e)
    return ans


def sides(edges, labels):
    ans = set()
    alltax = frozenset(labels.values())
    for removed, (a, b) in enumerate(edges):
        A = neighbors([e for i, e in enumerate(edges) if i != removed])
        seen = {a}
        todo = [a]
        for u in todo:
            for v, _ in A[u]:
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        if b in seen:
            continue
        L = frozenset(t for v, t in labels.items() if v in seen)
        R = alltax - L
        if min(len(L), len(R)) >= 2:
            ans.add(frozenset([L, R]))
    return ans


def validate_graph(edges, hybrid):
    indeg = defaultdict(int)
    outdeg = defaultdict(int)
    for u, v in edges:
        indeg[v] += 1
        outdeg[u] += 1
    assert (indeg[4], outdeg[4]) == (0, 2)
    for v in range(4):
        assert (indeg[v], outdeg[v]) == (1, 0)
    assert (indeg[hybrid], outdeg[hybrid]) == (2, 1)
    for v in range(5, 9):
        if v != hybrid:
            assert (indeg[v], outdeg[v]) == (1, 2)
    for i in range(9):
        assert path(edges, 4, i) or i == 4
    # Verify directed acyclicity by a literal topological sweep.
    todo = [4]
    seen = set()
    while todo:
        u = todo.pop()
        seen.add(u)
        for a, b in edges:
            if a == u:
                indeg[b] -= 1
                if indeg[b] == 0:
                    todo.append(b)
    assert len(seen) == 9


def switch(edges, weights, deleted):
    return (
        [e for i, e in enumerate(edges) if i != deleted],
        [w for i, w in enumerate(weights) if i != deleted],
    )


def path_pairs(edges, weights, deletions, gamma=Q(1, 2)):
    out = []
    for a, b in PAIRS:
        terms = []
        for de in deletions:
            E, W = switch(edges, weights, de)
            assert len(E) == 8
            terms.append(prod(W[e] for e in path(E, a, b)))
        out.append(gamma * terms[0] + (1 - gamma) * terms[1])
    return tuple(out)


def P(theta, i, j):
    return (1 + 3 * theta) / 4 if i == j else (1 - theta) / 4


def jc_law(edges, weights, deletions, gamma=Q(1, 2)):
    out = {pattern: Q(0) for pattern in product(range(4), repeat=4)}
    for deleted, prob in zip(deletions, [gamma, 1 - gamma]):
        E, W = switch(edges, weights, deleted)
        children = defaultdict(list)
        for (u, v), w in zip(E, W):
            children[u].append((v, w))
        for pattern in out:
            cache = {}

            def L(v, state, cache=cache, pattern=pattern, children=children):
                key = (v, state)
                if key in cache:
                    return cache[key]
                if v < 4:
                    ans = Q(state == pattern[v])
                else:
                    ans = prod(
                        sum(P(w, state, t) * L(c, t) for t in range(4)) for c, w in children[v]
                    )
                cache[key] = ans
                return ans

            out[pattern] += prob * sum(L(4, s) for s in range(4)) / 4
    assert sum(out.values()) == 1 and all(v > 0 for v in out.values())
    return out


def pair_marginal(law, a, b):
    M = [[Q(0) for _ in range(4)] for _ in range(4)]
    for pattern, p in law.items():
        M[pattern[a]][pattern[b]] += p
    return M


def fourth(law):
    chi = [1, 1, -1, -1]
    return sum(p * prod(chi[s] for s in pattern) for pattern, p in law.items())


def rational_family(q, h, t, pA, pB, pC, pD):
    assert 2 * h * h == 1 + q * q
    k = q * q / 4
    target = h / (1 + k)
    r = (1 + target) / 2
    s = target / r
    # The AC root factors satisfy (2q/(1+q))*((1+q)/2)=q.
    r1 = 2 * q / (1 + q)
    r2 = (1 + q) / 2
    cyc = [r1, r2, pA, q, pB, t, pC, t, pD]
    tri = [q / 2, q / 2, 2 * pB, 2 * pC, r, r, s, pA * q / h, pD * t * h]
    assert all(0 < w < 1 for w in cyc + tri)
    return cyc, tri


def graft(edges, widths):
    E = edges[:]
    labels = {}
    nextid = 9
    blocks = {}

    def branch(v, n, block):
        nonlocal nextid
        if n == 1:
            lab = f"{block}:{len(blocks[block])}"
            labels[v] = lab
            blocks[block].add(lab)
            return
        u, w = nextid, nextid + 1
        nextid += 2
        E.extend([(v, u), (v, w)])
        branch(u, n // 2, block)
        branch(w, n - n // 2, block)

    for i, n in enumerate(widths):
        blocks[i] = set()
        branch(i, n, i)
    return E, labels, blocks


def joint_network():
    edges = [(4, 8), (4, 6), (5, 1), (6, 2), (5, 7), (6, 7), (8, 5), (7, 0), (7, 3)]
    labels = {i: i for i in range(4)}
    assert not sides(edges, labels)
    # All paths from the root to a leaf have length seven.
    t = [2, 2, 5, 5, 2, 2, 1, 2, 2]
    j = [1, 2, 5, 5, 3, 3, 1, 2, 2]
    for removed in (4, 5):
        for network, lengths in ((TRIANGLE, t), (edges, j)):
            E, W = switch(network, lengths, removed)
            assert all(sum(W[e] for e in path(E, 4, i)) == 7 for i in labels)
        ET, WT = switch(TRIANGLE, t, removed)
        EJ, WJ = switch(edges, j, removed)
        for a, b in PAIRS:
            assert sum(WT[e] for e in path(ET, a, b)) == sum(WJ[e] for e in path(EJ, a, b))
    gamma = Q(3, 7)
    assert jc_law(TRIANGLE, [Q(1, 2) ** x for x in t], [5, 4], gamma) == jc_law(
        edges, [Q(1, 2) ** x for x in j], [5, 4], gamma
    )


def main():
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    check_distances()
    check_order()
    joint_network()
    validate_graph(CYCLE, 8)
    validate_graph(TRIANGLE, 7)
    labels = {i: i for i in range(4)}
    assert not sides(CYCLE, labels)
    assert sides(TRIANGLE, labels) == {frozenset([frozenset([0, 3]), frozenset([1, 2])])}
    cyc = [Q(2, 7), Q(1, 2), Q(1, 4), Q(1, 7), Q(1, 4), Q(1, 2), Q(1, 4), Q(1, 2), Q(1, 4)]
    tri = [Q(1, 14), Q(1, 14), Q(1, 2), Q(1, 2), Q(4, 5), Q(4, 5), Q(175, 197), Q(1, 20), Q(5, 56)]
    K = path_pairs(CYCLE, cyc, [7, 5])
    L = path_pairs(TRIANGLE, tri, [5, 4])
    expected = (Q(1, 112), Q(1, 112), Q(1, 224), Q(1, 784), Q(25, 1568), Q(25, 1568))
    assert K == L == expected
    lawC = jc_law(CYCLE, cyc, [7, 5])
    lawT = jc_law(TRIANGLE, tri, [5, 4])
    for (a, b), z in zip(PAIRS, K):
        A = pair_marginal(lawC, a, b)
        B = pair_marginal(lawT, a, b)
        assert A == B
        assert A == [
            [(1 + 3 * z) / 16 if i == j else (1 - z) / 16 for j in range(4)] for i in range(4)
        ]
    assert fourth(lawC) == Q(1, 3584)
    assert fourth(lawT) == Q(1, 175616)
    assert lawC != lawT
    tv = sum(abs(lawC[p] - lawT[p]) for p in lawC) / 2
    cases = 0
    for m in [Q(i, 100) for i in range(30, 50)]:
        q = (2 * m * m - 4 * m + 1) / (2 * m * m - 1)
        h = 1 + m * (q - 1)
        for j in range(1, 7):
            pp = [Q(j + 1, 30), Q(j + 2, 35), Q(j + 3, 40), Q(j + 4, 45)]
            C, T = rational_family(q, h, Q(1, 2), *pp)
            assert path_pairs(CYCLE, C, [7, 5]) == path_pairs(TRIANGLE, T, [5, 4])
            cases += 1
    grafts = 0
    for widths in product(range(1, 5), repeat=4):
        EC, LC, BC = graft(CYCLE, widths)
        ET, LT, BT = graft(TRIANGLE, widths)
        assert BC == BT
        target = frozenset([frozenset(BC[0] | BC[3]), frozenset(BC[1] | BC[2])])
        assert target not in sides(EC, LC) and target in sides(ET, LT)
        grafts += 1
    # Check the general inverse symbolically, independently of Lean's statements.
    import sympy as S

    a, b, c, d, k, f, g, q, u, t = S.symbols("a b c d k f g q u t", nonzero=True)
    pa, pb, pc, pd = a * u, b * f / (q * u), c * g / (q * u), d / (q * t * u)
    C = [
        pa * pb * q,
        pa * pc * q,
        pa * pd * q * t,
        pb * pc * q * q,
        pb * pd * t * (1 + q * q) / 2,
        pc * pd * t * (1 + q * q) / 2,
    ]
    T = [a * b * f, a * c * g, a * d, b * c * k, b * d * f, c * d * g]
    relations = [u * u * k - f * g, 2 * q * q * u * u - 1 - q * q]
    basis = S.groebner(relations, u, q, f, g, k, a, b, c, d, t)
    for x, y in zip(C, T):
        numerator = S.fraction(S.cancel(x - y))[0]
        assert basis.reduce(numerator)[1] == 0
    gap = pa * pb * pc * pd * q * t - a * b * c * d * k - 2 * a * b * c * d * (f * g - k)
    assert basis.reduce(S.fraction(S.cancel(gap))[0])[1] == 0
    assert tv > 0 and cases > 0 and grafts > 0
    print("PASS literal paths, rational collision family, exact site laws and grafted splits")


if __name__ == "__main__":
    main()
