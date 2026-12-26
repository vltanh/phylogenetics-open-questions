"""Exact, standard-library checks of the additive OLS NNI counterexample."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations

MASSES = (400, 30, 2, 1, 1, 20)
START = ((0, 6), (1, 6), (2, 7), (6, 7), (3, 8), (7, 8), (4, 9), (5, 9), (8, 9))
TRUE = ((0, 6), (1, 7), (3, 7), (2, 8), (4, 8), (6, 8), (6, 9), (7, 9), (5, 9))
TRUE_LENGTHS = (1, 1, 1, 1, 1, 9, 1, 15, 1)
ESCAPE = ((0, 6), (1, 8), (2, 7), (6, 7), (3, 8), (6, 8), (4, 9), (5, 9), (7, 9))


def adjacency(edges):
    result = defaultdict(set)
    for u, v in edges:
        result[u].add(v)
        result[v].add(u)
    return result


def below_masks(edges, leaves):
    graph = adjacency(edges)

    @cache
    def below(u, parent):
        if u < leaves:
            return 1 << u
        return sum(below(v, u) for v in graph[u] if v != parent)

    return graph, {(u, v): below(u, v) for u in graph for v in graph[u]}


def expand(cores, masses):
    leaves = sum(masses)
    next_leaf = 0
    next_internal = leaves + 4
    clade_edges = []
    roots = []

    def clade(size):
        nonlocal next_leaf, next_internal
        if size == 1:
            root = next_leaf
            next_leaf += 1
            return root
        root = next_internal
        next_internal += 1
        a, b = clade(size // 2), clade((size + 1) // 2)
        clade_edges.extend(((root, a), (root, b)))
        return root

    for size in masses:
        roots.append(clade(size))
    remap = roots + list(range(leaves, leaves + 4))
    return [tuple((remap[u], remap[v]) for u, v in core) + tuple(clade_edges)
            for core in cores]


def means(truth, lengths, leaves):
    _, masks = below_masks(truth, leaves)
    splits = [(masks[e], length) for e, length in zip(truth, lengths)]

    @cache
    def mean(A, B):
        a, b = A.bit_count(), B.bit_count()
        total = 0
        for S, length in splits:
            x, y = (A & S).bit_count(), (B & S).bit_count()
            total += length * (x * (b - y) + (a - x) * y)
        return Fraction(total, a * b)

    return lambda A, B: mean(*sorted((A, B)))


def corners(graph, masks, edge):
    x, y = edge
    left = [masks[u, x] for u in sorted(graph[x] - {y})]
    right = [masks[u, y] for u in sorted(graph[y] - {x})]
    return (*left, *right)


def cross_weight(A, B, C, D):
    a, b, c, d = [x.bit_count() for x in (A, B, C, D)]
    return Fraction(a * d + b * c, (a + b) * (c + d))


def ols_length(edges, leaves, mean):
    """Score directly by summing the individual OLS edge estimates."""
    graph, masks = below_masks(edges, leaves)
    length = 0
    for u, v in edges:
        if v < leaves:
            u, v = v, u
        if u < leaves:
            A, B = [masks[x, v] for x in graph[v] - {u}]
            X = 1 << u
            length += (mean(A, X) + mean(B, X) - mean(A, B)) / 2
        else:
            A, B, C, D = corners(graph, masks, (u, v))
            w = cross_weight(A, B, C, D)
            crosses = w * (mean(A, C) + mean(B, D)) + (1 - w) * (mean(A, D) + mean(B, C))
            length += (crosses - mean(A, B) - mean(C, D)) / 2
    return length


def nni(edges, edge, a, c):
    x, y = edge
    old = {frozenset((x, a)), frozenset((y, c))}
    return tuple(e for e in edges if frozenset(e) not in old) + ((x, c), (y, a))


def center_cost(A, B, C, D, mean):
    w = cross_weight(A, B, C, D)
    return (mean(A, B) + mean(C, D) + w * (mean(A, C) + mean(B, D))
            + (1 - w) * (mean(A, D) + mean(B, C))) / 2


def canonical_splits(edges, leaves):
    _, masks = below_masks(edges, leaves)
    full = (1 << leaves) - 1
    return {min(masks[e], full ^ masks[e]) for e in edges}


def main():
    leaves = sum(MASSES)
    start, truth, escape = expand((START, TRUE, ESCAPE), MASSES)
    lengths = TRUE_LENGTHS + (1,) * (len(truth) - len(TRUE_LENGTHS))
    mean = means(truth, lengths, leaves)
    graph, masks = below_masks(start, leaves)
    start_score = ols_length(start, leaves, mean)
    truth_score = ols_length(truth, leaves, mean)
    assert truth_score == sum(lengths) < start_score
    core_edges = set(start[i] for i in (3, 5, 8))

    core_deltas = {}
    for edge in start:
        if min(edge) < leaves:
            continue
        A, B, C, D = corners(graph, masks, edge)
        current = center_cost(A, B, C, D, mean)
        contrasts = [
            center_cost(A, C, B, D, mean) - current,
            center_cost(A, D, B, C, mean) - current,
        ]
        assert all(delta > 0 for delta in contrasts)
        if edge in core_edges:
            x, y = edge
            a, b = sorted(graph[x] - {y})
            c, d = sorted(graph[y] - {x})
            swapped = [nni(start, edge, b, c), nni(start, edge, b, d)]
            assert [ols_length(t, leaves, mean) - start_score for t in swapped] == contrasts
            core_deltas[edge] = contrasts

    for edge, contrasts in sorted(core_deltas.items()):
        print("Core edge", edge, "signed changes", *map(str, contrasts))
    escape_delta = ols_length(escape, leaves, mean) - start_score
    assert escape_delta < 0
    assert len(canonical_splits(start, leaves) - canonical_splits(truth, leaves)) == 3
    print("One unrestricted SPR change", escape_delta)
    print(f"All {2 * (leaves - 3)} NNI alternatives strictly worsen the exact OLS score.")


if __name__ == "__main__":
    main()
