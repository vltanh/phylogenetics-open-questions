#!/usr/bin/env python3
"""Check subtree marginals by leaf deletion and unary suppression."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product


def minimum_label(tree):
    return tree if isinstance(tree, int) else minimum_label(tree[0])


def fork(left, right):
    return (left, right) if minimum_label(left) < minimum_label(right) else (right, left)


@lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    result = []
    # Fix the smallest leaf in the first child to avoid child-swap duplicates.
    rest = labels[1:]
    for size in range(len(rest)):
        for chosen in combinations(rest, size):
            left = (labels[0],) + chosen
            right = tuple(label for label in rest if label not in chosen)
            result.extend((a, b) for a in trees(left) for b in trees(right))
    return tuple(result)


def leaves(tree):
    if isinstance(tree, int):
        return frozenset((tree,))
    return leaves(tree[0]) | leaves(tree[1])


def restrict(tree, keep):
    """Delete unselected leaves, suppress unary vertices, forget child order."""
    if isinstance(tree, int):
        return tree if tree in keep else None
    left, right = (restrict(child, keep) for child in tree)
    if left is None:
        return right
    if right is None:
        return left
    return fork(left, right)


def triple(a, b, c):
    assert len({a, b, c}) == 3
    return fork(fork(a, b), c)


def true_block(index):
    return triple(3*index, 3*index+1, 3*index+2)


def false_block(index):
    return triple(3*index+1, 3*index+2, 3*index)


def canonical(bits):
    result = 3 * len(bits)  # anchor
    for index in reversed(range(len(bits))):
        result = fork(true_block(index) if bits[index] else false_block(index), result)
    return result


def separation_queries(block_count):
    for i, j in permutations(range(block_count), 2):
        for p, q in combinations(range(3), 2):
            for r in range(3):
                yield triple(3*i+p, 3*i+q, 3*j+r)


def displayed(tree, query):
    return restrict(tree, leaves(query)) == query


def audit_tree_semantics():
    queries = tuple(separation_queries(2))
    pair = fork(true_block(0), true_block(1))
    total = separated = 0
    for tree in trees(tuple(range(7))):
        total += 1
        xs = [displayed(tree, true_block(i)) for i in range(2)]
        guards = [[displayed(tree, fork(true_block(i), x))
                   for x in range(7) if x not in leaves(true_block(i))]
                  for i in range(2)]
        assert all(not any(gs) or xs[i] for i, gs in enumerate(guards))
        if all(not xs[i] or all(gs) for i, gs in enumerate(guards)):
            assert displayed(tree, pair) == all(xs)
        if all(displayed(tree, query) for query in queries):
            separated += 1
            expected = displayed(tree, true_block(0)) and displayed(tree, true_block(1))
            assert displayed(tree, pair) == expected, tree
    assert total == 10395
    assert separated > 0
    for bits in product((False, True), repeat=2):
        tree = canonical(bits)
        assert leaves(tree) == frozenset(range(7))
        assert all(displayed(tree, query) for query in queries)
        for i in range(2):
            assert displayed(tree, true_block(i)) == bits[i]
        assert displayed(tree, pair) == all(bits)
    return total, separated


def proper_coloring(vertex_count, edges):
    return next((coloring for coloring in product(range(3), repeat=vertex_count)
                 if all(coloring[u] != coloring[v] for u, v in edges)), None)


def reduction_queries(vertex_count, edges, alpha):
    block_count = 3 * vertex_count + 1
    beta = alpha + (1-alpha)/3
    queries = {}

    def add(query, value):
        if query in queries:
            assert queries[query] == value
        queries[query] = value

    for query in separation_queries(block_count):
        add(query, Fraction(1))
    add(triple(0, 1, 3*block_count), Fraction(1))
    add(true_block(0), alpha)
    for v in range(vertex_count):
        for color in range(3):
            index = 1 + 3*v + color
            add(true_block(index), beta)
            add(fork(true_block(0), true_block(index)), alpha)
        for first, second in combinations(range(3), 2):
            add(fork(true_block(1+3*v+first), true_block(1+3*v+second)), alpha)
    for u, v in edges:
        for color in range(3):
            add(fork(true_block(1+3*u+color), true_block(1+3*v+color)), alpha)
    return queries


def four_atoms(vertex_count, coloring, alpha):
    block_count = 3 * vertex_count + 1
    atoms = [(alpha, canonical((True,) * block_count))]
    for shift in range(3):
        bits = (False,) + tuple((coloring[v]+shift) % 3 == color
                               for v in range(vertex_count) for color in range(3))
        atoms.append(((1-alpha)/3, canonical(bits)))
    return atoms


def audit_distributions():
    graphs = [
        (0, ()),
        (1, ()),
        (2, ((0, 1),)),
        (3, ((0, 1), (1, 2), (0, 2))),
        (4, ((0, 1), (1, 2), (2, 3), (0, 3))),
        (5, ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4))),
    ]
    instances = marginal_checks = 0
    for n, edges in graphs:
        coloring = proper_coloring(n, edges)
        assert coloring is not None
        for alpha in (Fraction(1, 7), Fraction(1, 2), Fraction(99, 100)):
            queries = reduction_queries(n, edges, alpha)
            assert frozenset().union(*(leaves(query) for query in queries)) == frozenset(range(9*n+4))
            atoms = four_atoms(n, coloring, alpha)
            assert sum(weight for weight, _ in atoms) == 1
            assert all(weight >= 0 for weight, _ in atoms)
            assert all(leaves(tree) == frozenset(range(9*n+4)) for _, tree in atoms)
            all_true = canonical((True,) * (3*n+1))
            assert all(displayed(all_true, query) for query in queries)
            for query, required in queries.items():
                actual = sum(weight for weight, tree in atoms if displayed(tree, query))
                assert actual == required, (n, edges, alpha, query, required, actual)
                assert required >= alpha and len(leaves(query)) in (3, 6)
                marginal_checks += 1
            interior = {q: p for q, p in queries.items() if p != 1}
            for i in range(3*n+1):
                t = true_block(i)
                for x in range(9*n+4):
                    if x not in leaves(t):
                        guard = fork(t, x)
                        assert interior.setdefault(guard, interior[t]) == interior[t]
            assert frozenset().union(*(leaves(q) for q in interior)) == frozenset(range(9*n+4))
            assert all(displayed(all_true, q) for q in interior)
            assert len(interior) <= 1+15*n+3*n*n+(3*n+1)*(9*n+1)
            for q, p in interior.items():
                assert len(leaves(q)) in (3, 4, 6)
                assert p in (alpha, (1+2*alpha)/3) and p < 1
                assert sum(w for w, t in atoms if displayed(t, q)) == p
                marginal_checks += 1
            if n:
                assert len({t for w, t in atoms if w > 0}) == 4
            instances += 1
    # The reverse coloring conditions cannot be met on K4, regardless of weights.
    assert proper_coloring(4, tuple(combinations(range(4), 2))) is None
    return instances, marginal_checks


def main():
    audit_tree_semantics()
    audit_distributions()
    print("Pruning, conjunction, interior guards, coverage and exact marginals passed.")


if __name__ == "__main__":
    main()
