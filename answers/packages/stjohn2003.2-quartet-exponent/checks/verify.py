"""Independent finite checks of the embedding and probability calculation."""
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, product


def connect(graph, x, y):
    graph[x].add(y)
    graph[y].add(x)


def distances(graph, source):
    depth = {source: 0}
    pending = deque([source])
    while pending:
        x = pending.popleft()
        for y in graph[x]:
            if y not in depth:
                depth[y] = depth[x] + 1
                pending.append(y)
    return depth


def caterpillar(n):
    graph = defaultdict(set)
    for edge in (("w", "b"), ("w", "x"), ("w", "y"), ("x", "c"),
                 ("y", "d"), ("y", "d'")):
        connect(graph, *edge)
    path = ["x", *(f"h{i}" for i in range(n - 5)), "a"]
    for x, y in zip(path, path[1:]):
        connect(graph, x, y)
    for i, x in enumerate(path[1:-1]):
        connect(graph, x, f"z{i}")
    return graph


def check_embedding(n):
    graph = caterpillar(n)
    tips = [tip for tip in graph if len(graph[tip]) == 1]
    assert len(tips) == n
    assert len(graph) == 2 * n - 2
    assert all(len(adjacent) in (1, 3) for adjacent in graph.values())
    d = {tip: distances(graph, tip) for tip in tips}
    assert max(d[x][y] for x, y in combinations(tips, 2)) == n - 1
    assert d["a"]["x"] == n - 4
    assert (d["b"]["c"], d["b"]["d"], d["c"]["d"]) == (3, 3, 4)
    assert d["a"]["c"] + d["b"]["d"] < d["a"]["d"] + d["b"]["c"]
    if n >= 6:
        assert (d["z0"]["c"], d["z0"]["d"]) == (3, 5)


def transition(signal, i, j):
    return (signal if i == j else 0) + (1 - signal) / 4


def local_laws(one_edge, n):
    """Sum over x and w, and compute the common short-leaf law by a star."""
    long_arm = one_edge ** (n - 4)
    two_edge = one_edge**2
    p, q = {}, {}
    states = range(4)
    for a, b, c, d in product(states, repeat=4):
        p[a, b, c, d] = sum(
            F(1, 4) * transition(one_edge, w, x)
            * transition(long_arm, x, a)
            * transition(one_edge, w, b)
            * transition(one_edge, x, c)
            * transition(two_edge, w, d)
            for w, x in product(states, repeat=2)
        )
    for a, b, c, d in p:
        q[a, b, c, d] = p[a, b, d, c]
    return p, q


def check_masses(n, one_edge):
    p, q = local_laws(one_edge, n)
    assert sum(p.values()) == sum(q.values()) == 1
    states = range(4)
    long_arm = one_edge ** (n - 4)
    for b, c, d in product(states, repeat=3):
        short_star = sum(
            F(1, 4) * transition(one_edge, w, b)
            * transition(one_edge**2, w, c) * transition(one_edge**2, w, d)
            for w in states
        )
        assert short_star == sum(p[a, b, c, d] for a in states)
        assert short_star == sum(q[a, b, c, d] for a in states)
        assert all(q[a, b, c, d] >= (1 - long_arm) * short_star / 4 for a in states)
    chi_squared = sum((p[z] - q[z])**2 / q[z] for z in p)
    assert 0 < chi_squared <= 8 * long_arm**2 / (1 - long_arm)


def binary_trees(n):
    """All leaf-labeled trees obtained by repeatedly inserting the next leaf."""
    if n == 3:
        yield {0: {-1}, 1: {-1}, 2: {-1}, -1: {0, 1, 2}}
        return
    for tree in binary_trees(n - 1):
        for x in tree:
            for y in tree[x]:
                if x >= y:
                    continue
                updated = {v: set(neighbors) for v, neighbors in tree.items()}
                updated[x].remove(y)
                updated[y].remove(x)
                tip = n - 1
                internal = 2 - n
                updated[tip] = set()
                updated[internal] = set()
                for endpoint in (x, y, tip):
                    connect(updated, internal, endpoint)
                yield updated


def check_pair_count(tree, n):
    histogram = Counter()
    for x in range(n):
        d = distances(tree, x)
        histogram.update(n - 1 - d[y] for y in range(x + 1, n))
    full = 0
    for j in range(n):
        full += histogram[j]
        assert full <= 9 * (j + 1)**2
    assert full == n * (n - 1) // 2


def main():
    for n in range(5, 101):
        check_embedding(n)
    for n, signal in product((5, 6, 12, 100), (F(1, 3), F(2, 3), F(9, 10))):
        check_masses(n, signal)
    tree_count = 0
    for n in range(4, 9):
        for tree in binary_trees(n):
            check_pair_count(tree, n)
            tree_count += 1
    assert tree_count == 11463
    print(f"Checked 96 caterpillars, 12 exact quartet laws, and {tree_count} binary trees.")


if __name__ == "__main__":
    main()
