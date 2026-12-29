"""Exact small-tree checks for the stepwise parsimony manuscript."""
from fractions import Fraction
from functools import cache
from itertools import product
from random import Random


@cache
def trees(n):
    if n == 2:
        return (((0, 1),),)
    return tuple(child for parent in trees(n - 1)
                 for child in grafts(parent, n - 1))


@cache
def grafts(tree, new):
    vertex = min(-1, min(min(edge) for edge in tree) - 1)
    return tuple(tree[:index] + tree[index + 1:] + ((a, vertex), (b, vertex), (new, vertex))
                 for index, (a, b) in enumerate(tree))


@cache
def leaf_rooted(tree):
    graph = {}
    for a, b in tree:
        graph.setdefault(a, []).append(b)
        graph.setdefault(b, []).append(a)

    def descend(node, parent):
        if node >= 0:
            return node
        return tuple(descend(child, node) for child in graph[node] if child != parent)

    return 0, descend(graph[0][0], 0)


@cache
def fitch(tree, column):
    def visit(node):
        if isinstance(node, int):
            return 1 << column[node], 0
        left_mask, left_score = visit(node[0])
        right_mask, right_score = visit(node[1])
        inter = left_mask & right_mask
        return inter or (left_mask | right_mask), left_score + right_score + (not inter)

    return visit(leaf_rooted(tree))[1]


def score(tree, columns, weights):
    return sum(weight * fitch(tree, column) for column, weight in zip(columns, weights))


def best_insertion_trace(columns, weights, order):
    tree = trees(2)[0]
    for n in range(3, len(order) + 1):
        prefix = tuple(tuple(col[i] for i in order[:n]) for col in columns)
        tree = min(grafts(tree, n - 1), key=lambda child: score(child, prefix, weights))
    ordered = tuple(tuple(col[i] for i in order) for col in columns)
    return score(tree, ordered, weights)


def binary_extensions():
    pairs = 0
    for n in range(3, 7):
        columns = tuple((0,) + suffix for suffix in product(range(2), repeat=n - 1))
        for final in trees(n):
            full_splits = [col for col in columns if fitch(final, col) <= 1]
            for prefix in trees(n - 1):
                family = [col for col in full_splits if fitch(prefix, col[:-1]) <= 1]
                # Every smaller family is also extendible if this maximal one is.
                assert any(all(fitch(child, col) <= 1 for col in family)
                           for child in grafts(prefix, n - 1))
                pairs += 1
    return pairs


def minimal_witness():
    columns = ((0, 1, 0, 0, 1), (0, 1, 2, 0, 2))
    weights = (1, 1)
    assert min(score(t, columns, weights) for t in trees(5)) == 3
    assert {score(t, tuple(c[:-1] for c in columns), weights) for t in trees(4)} == {3}
    # On this generated quartet, leaf 0 and leaf 2 form the first cherry.
    prefix = (((0, -1), (2, -1), (1, -2), (-1, -2), (3, -2)))
    assert min(score(t, columns, weights) for t in grafts(prefix, 4)) == 4
    assert [{i for i, t in enumerate(grafts(prefix, 4)) if fitch(t, col) == lower}
            for col, lower in zip(columns, (1, 2))] == [{2}, {1}]


def metric_checks():
    random = Random(19935)
    instances = 0
    for n in range(3, 7):
        for _ in range(35):
            weights = tuple(random.randrange(1, 5) for _ in range(4))
            columns = tuple(tuple(random.randrange(3) for _ in range(n)) for _ in weights)
            optimum = min(score(t, columns, weights) for t in trees(n))

            def distance(i, j):
                return sum(w for col, w in zip(columns, weights) if col[i] != col[j])

            order = list(range(n))
            random.shuffle(order)
            arbitrary = best_insertion_trace(columns, weights, order)
            prefixes = [min(distance(order[i], order[j]) for j in range(i))
                        for i in range(1, n)]
            assert arbitrary <= sum(prefixes) <= 2 * sum(Fraction(1, i) for i in range(2, n + 1)) * optimum
            prim = [order[0]]
            while len(prim) < n:
                prim.append(min((j for j in range(n) if j not in prim),
                                key=lambda j: min(distance(i, j) for i in prim)))
            prim_score = best_insertion_trace(columns, weights, prim)
            assert optimum <= prim_score <= (2 - Fraction(2, n)) * optimum
            instances += 1
    return instances


if __name__ == "__main__":
    minimal_witness()
    print(f"Verified perfect five-leaf witness, {binary_extensions()} binary extension pairs, "
          f"and {metric_checks()} weighted metric approximation instances.")
