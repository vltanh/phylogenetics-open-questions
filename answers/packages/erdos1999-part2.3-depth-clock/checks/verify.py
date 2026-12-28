"""Check the weighted-depth formula, sharp family, and optimal clock fit."""
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from random import Random


def add(tree, left, right, weight):
    tree.setdefault(left, {})[right] = weight
    tree.setdefault(right, {})[left] = weight


def distances(tree, root, forbidden=None):
    result = {root: 0}
    todo = [(root, forbidden)]
    while todo:
        vertex, parent = todo.pop()
        for other, weight in tree[vertex].items():
            if other != parent:
                result[other] = result[vertex] + weight
                todo.append((other, vertex))
    return result


def edges(tree):
    return [(u, v, w) for u in tree for v, w in tree[u].items() if u < v]


def summary(tree, check_quartets=True):
    leaves = {u for u in tree if len(tree[u]) == 1}
    matrix = {u: distances(tree, u) for u in leaves}
    diameter = max(matrix[u][v] for u, v in combinations(leaves, 2))

    @cache
    def component(vertex, parent):
        children = [(component(child, vertex), weight)
                    for child, weight in tree[vertex].items() if child != parent]
        if not children:
            return 0, 0, 0, 0
        ((m1, M1, D1, F1), w1), ((m2, M2, D2, F2), w2) = children
        minimum_cross = m1 + w1 + m2 + w2
        maximum_cross = M1 + w1 + M2 + w2
        minimum = min(m1 + w1, m2 + w2)
        maximum = max(M1 + w1, M2 + w2)
        within = max(D1, D2, maximum_cross)
        return minimum, maximum, within, max(F1, F2, within - minimum_cross)

    def direction(u, v):
        return tree[u][v] + component(v, u)[0]

    fits = {}
    depths = []
    for u, v, w in edges(tree):
        m1, _, _, f1 = component(u, v)
        m2, _, _, f2 = component(v, u)
        fits[u, v] = Fraction(max(diameter - w - m1 - m2, f1, f2), 2)
        if u in leaves or v in leaves:
            continue
        incident = [(u, x) for x in tree[u] if x != v]
        incident += [(v, x) for x in tree[v] if x != u]
        a, b, c, d = [direction(x, y) for x, y in incident]
        local = max(a + b, c + d, w + max(a, b) + max(c, d))
        if check_quartets:
            options = [leaves & distances(tree, y, x).keys() for x, y in incident]
            brute = min(max(matrix[i][j] for i, j in combinations(q, 2))
                        for q in product(*options))
            assert local == brute
        depths.append(local)
    return max(depths), diameter, fits, matrix


def brute_fit(tree, edge, matrix):
    """Enumerate observed pair distances by LCA after rooting on one edge."""
    tree = {v: neighbors.copy() for v, neighbors in tree.items()}
    u, v = edge
    w = tree[u].pop(v)
    del tree[v][u]
    root = max(tree) + 1
    add(tree, root, u, Fraction(w, 2))
    add(tree, root, v, Fraction(w, 2))

    ancestor = {root: root}
    pending = [root]
    while pending:
        vertex = pending.pop()
        for child in tree[vertex]:
            if child != ancestor[vertex]:
                ancestor[child] = vertex
                pending.append(child)

    @cache
    def chain(vertex):
        if vertex == root:
            return [root]
        return [vertex] + chain(ancestor[vertex])

    observed = {}
    for a, b in combinations(matrix, 2):
        lca = next(v for v in chain(a) if v in chain(b))
        observed.setdefault(lca, []).append(matrix[a][b])
    discrepancies = [max(ds) - min(observed[ancestor])
                     for v, ds in observed.items() for ancestor in chain(v)]
    error = Fraction(max(discrepancies), 2)
    fitted = {
        v: max(0, max(d for w, ds in observed.items() if v in chain(w)
                      for d in ds) - error)
        for v in observed
    }
    for v in observed:
        if v != root:
            assert fitted[v] <= fitted[ancestor[v]]
    assert max(abs(z - d) for v, z in fitted.items() for d in observed[v]) == error
    return error


def caterpillar(minimum, maximum):
    s = minimum / 8
    b = 2 * s
    last = (maximum - b - s) // s
    tree = {}
    for side in range(2):
        first = side * (last + 1)
        for i in range(last + 1):
            vertex = first + i
            if i:
                add(tree, vertex - 1, vertex, s)
            leaf = 2 * (last + 1) + vertex
            pendant = max(s, minimum - b - i * s) if i < last else maximum - b - i * s
            add(tree, vertex, leaf, pendant)
            if i == last:
                add(tree, vertex, 4 * (last + 1) + side, pendant)
    add(tree, 0, last + 1, 2 * b)
    return tree, (0, last + 1), b


def random_tree(rng, leaf_count):
    tree = {}
    for leaf in range(1, 4):
        add(tree, 0, leaf, Fraction(rng.randrange(5), 2))
    for i in range(4, leaf_count + 1):
        u, v, w = rng.choice(edges(tree))
        del tree[u][v]
        del tree[v][u]
        branch = 2 * i - 4
        add(tree, u, branch, w + Fraction(1, 4))
        add(tree, v, branch, Fraction(1, 4))
        add(tree, branch, branch + 1, Fraction(rng.randrange(5), 2))
    return tree


def main():
    rng = Random(810)
    for _ in range(200):
        tree = random_tree(rng, rng.randrange(4, 12))
        depth, diameter, fits, matrix = summary(tree)
        assert all(error == brute_fit(tree, edge, matrix) for edge, error in fits.items())
        assert Fraction(diameter - depth, 2) <= min(fits.values())
        for root in tree:
            leaf_distances = [value for u, value in distances(tree, root).items() if u in matrix]
            assert 2 * min(leaf_distances) <= depth
    sharp_count = 0
    for minimum in (Fraction(1, 3), Fraction(1), Fraction(7, 5), Fraction(8)):
        for ratio in (Fraction(1), Fraction(101, 100), Fraction(13, 10), Fraction(2), Fraction(4)):
            maximum = minimum * ratio
            tree, (u, v), b = caterpillar(minimum, maximum)
            depth, diameter, fits, matrix = summary(tree, check_quartets=False)
            heights = [b + value for x, value in distances(tree, u, v).items() if x in matrix]
            assert min(heights) == minimum and max(heights) == maximum
            assert depth == 2 * minimum and diameter == 2 * maximum
            assert min(fits.values()) == fits[u, v] == maximum - minimum
            sharp_count += 1
    print(f'Checked 200 weighted trees by enumeration and {sharp_count} sharp families.')


if __name__ == '__main__':
    main()
