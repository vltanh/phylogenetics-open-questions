"""Switch the constructed diagrams and test the coloring equivalence on small instances."""

from itertools import product, permutations
from reduction import circuit, profile, witness
from codisplay import tree_info


def codes(t):
    if isinstance(t, int):
        return str(t)
    return '(' + ','.join(sorted(map(codes, t))) + ')'


def check_switch(paths, tree):
    # Earlier labels are 0, 1, the selected pair representatives and their partners.
    rank = {v: i for i, v in enumerate([0, 1] + paths[1] + [paths[t][0] for t in paths[1]])}
    assert tree_info(tree)[0] == set(rank) == set(paths)
    assert all(rank[v] < rank[t] for v, row in paths.items() for t in row)
    assert all(sum(row.count(t) for row in paths.values()) == (2 if t else 0)
               for t in paths)
    parent = {}

    def orient(t):
        if isinstance(t, int):
            return t
        a, b = sorted(map(orient, t), key=rank.get)
        parent[b] = a
        return a

    assert orient(tree) == 0

    def read(v):
        t = v
        for i in reversed(range(len(paths[v]))):
            child = paths[v][i]
            if parent[child] == v and paths[v].index(child) == i:
                t = (t, read(child))
        return t

    assert codes(read(0)) == codes(tree)


def test_graphs():
    n = 3
    arcs = list(permutations(range(n), 2))
    for mask in product((False, True), repeat=len(arcs)):
        e = {a for a, b in zip(arcs, mask) if b}
        for color in product((False, True), repeat=n):
            red = {i for i in range(n) if color[i]}
            good = any(all(p.index(i) < p.index(j) or color[i] != color[j] for i, j in e)
                       for p in permutations(range(n)))
            try:
                paths = witness(n, e, red)
            except ValueError:
                assert not good
            else:
                assert good
                for t in profile(n, e):
                    check_switch(paths, t)


def test_clauses():
    for clause in product((1, -1, 2, -2), repeat=3):
        clauses = [clause, (-1, -1, 2)]
        n, edges = circuit(2, clauses)
        for truth in product((False, True), repeat=2):
            def value(v):
                return v != 0 and truth[abs(v)-1] == (v > 0)
            ok = all(any(map(value, c)) for c in clauses)
            colors = [False, True, truth[0], not truth[0], truth[1], not truth[1]]
            colors.extend(value(v) for c in clauses for v in (0, *c))
            try:
                paths = witness(n, edges, {i for i, c in enumerate(colors) if c})
            except ValueError:
                assert not ok
            else:
                assert ok
                if clause == (-1, -1, -1):
                    for t in profile(n, edges):
                        check_switch(paths, t)


if __name__ == '__main__':
    test_graphs()
    test_clauses()
    print('Dichromatic orders, clause circuits and explicit tree switchings passed.')
