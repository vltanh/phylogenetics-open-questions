"""Independent path, degree, time and multiset tests for the manuscript."""
from collections import Counter
from itertools import combinations
from solve import recover


def inspect(n, arcs, leaves):
    children = [{v for x, v in arcs if x == u} for u in range(n)]
    parents = [{v for v, x in arcs if x == u} for u in range(n)]
    assert all(0 <= x < y < n for x, y in arcs)
    assert set(leaves) == {v for v in range(n) if not children[v]}
    assert len(set(leaves.values())) == len(leaves)
    reach = [{v} for v in range(n)]
    for u in reversed(range(n)):
        for v in children[u]:
            reach[u] |= reach[v]
    assert len(reach[0]) == n
    cluster = [frozenset(leaves[z] for z in row if z in leaves) for row in reach]
    pcc = all(not (cluster[v] <= cluster[u]) or v in reach[u] or u in reach[v]
              for u in range(n) for v in range(n))
    code = [(cluster[u], sum(cluster[v] == cluster[u] for v in reach[u]) - 1)
            for u in range(n)]
    if pcc:
        assert len(set(code)) == n
    return children, parents, reach, cluster, code, pcc


def test_clock(branch):
    arcs = {(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (branch, 4),
            (1, 5), (2, 6), (3, 7), (4, 8)}
    out, inc, reach, clusters, code, pcc = inspect(9, arcs, dict(enumerate("xyzw", 5)))
    t = [0, 1, 1, 1, 1, 2, 2, 2, 2]
    assert all((t[u] == t[v] if len(inc[v]) > 1 else t[u] < t[v]) for u, v in arcs)
    assert all(not row or any(len(inc[v]) == 1 for v in row) for row in out)
    assert all(len(out[u]) != 1 or len(inc[u]) > 1 for u in range(9))
    assert {u for u in range(9) if len(inc[u]) > 1} == {3, 4}
    assert all(len(inc[u]) == 2 and len(out[u]) <= 2 for u in (3, 4))
    assert pcc
    return reach, Counter(clusters), {(code[u], code[v]) for u, v in arcs}


def check_reconstruction(n, arcs, leaves):
    out, inc, reach, clusters, code, pcc = inspect(n, arcs, leaves)
    if not pcc:
        return
    shortcuts = {(u, v) for u, v in arcs if any(
        w != v and v in reach[w] for w in out[u])}
    coded = {(code[u], code[v]) for u, v in arcs}
    if not shortcuts:
        assert recover(clusters, shortcuts=False) == coded
    if any(len(out[u]) == 1 and len(inc[u]) <= 1 for u in range(n)):
        return
    marks = set()
    for u in range(n):
        above = {v for v in inc[u] if (v, u) not in shortcuts}
        below = {v for v in out[u] if (u, v) not in shortcuts}
        if len(above) <= 1 and len(below) == 1:
            marks.add(u)
    tails = {u for u, _ in shortcuts}
    heads = {v for _, v in shortcuts}
    if (heads & tails) or (heads | tails) != marks:
        return
    for u, v in shortcuts:
        if any(v in reach[z] and u not in reach[z] for z in marks - {v}):
            return
    assert recover(clusters[::-1]) == coded
    return True


def example():
    # The overlapping cycles share the edge from the root to vertex 2.
    arcs = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (1, 8),
            (2, 8), (2, 9), (3, 9), (3, 10), (4, 5), (4, 6), (5, 6),
            (5, 11), (6, 12)}
    assert check_reconstruction(13, arcs, dict(enumerate("1234ab", 7)))


if __name__ == "__main__":
    left, right = test_clock(1), test_clock(2)
    assert left[:2] == right[:2] and left[2] != right[2]
    example()
    for n in range(1, 7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            arcs = {p for j, p in enumerate(pairs) if mask >> j & 1}
            if len({v for _, v in arcs}) != n-1:
                continue
            leaves = {v: str(v) for v in range(n) if v not in {u for u, _ in arcs}}
            check_reconstruction(n, arcs, leaves)
    print("Temporal collision, degree bounds and arc reconstruction verified.")
