#!/usr/bin/env python3
"""Verify the search and explicit gene-list realization on synthetic trees."""

from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product

from constrained_bme import (
    bme, connect, expand, legal_moves, maxcut_instance, maxcut_refinement,
    mean_internodes, nni, refine, refine_from_genes,
)
from verify import field8_product, lift, relabel


def literal_distance(tree, start):
    distance = {start: 0}
    pending = deque([start])
    while pending:
        vertex = pending.popleft()
        for neighbor in tree[vertex] - distance.keys():
            distance[neighbor] = distance[vertex] + 1
            pending.append(neighbor)
    return distance


def literal_splits(tree, labels):
    result = set()
    for left, neighbors in tree.items():
        for right in neighbors:
            if left >= right:
                continue
            side = {left}
            todo = [left]
            while todo:
                vertex = todo.pop()
                if vertex == left:
                    next_vertices = tree[vertex] - {right}
                else:
                    next_vertices = tree[vertex] - side
                for neighbor in next_vertices:
                    side.add(neighbor)
                    todo.append(neighbor)
            part = frozenset(side & labels)
            result.add(frozenset((part, labels - part)))
    return frozenset(result)


def literal_weights(tree, labels):
    return {(a, b): Fraction(1, 2 ** (distance[b] - 1))
            for a in labels for distance in [literal_distance(tree, a)]
            for b in labels if a < b}


def test_mixed_backbone():
    labels = frozenset(range(7))
    scaffold = {}
    for a, b in ((9, 10), (9, 0), (9, 1), (9, 2),
                 (10, 3), (10, 4), (10, 5), (10, 6)):
        connect(scaffold, a, b)
    mandatory = literal_splits(scaffold, labels)
    matrix = {pair: (3 * pair[0] + 5 * pair[1]**2) % 43
              for pair in combinations(sorted(labels), 2)}

    def score(tree):
        return sum(matrix[pair] * w for pair, w in literal_weights(tree, labels).items())

    pending = deque([expand(scaffold)])
    visited = set()
    while pending:
        tree, marks = pending.popleft()
        signature = literal_splits(tree, labels)
        if signature in visited:
            continue
        visited.add(signature)
        assert mandatory <= signature
        weights = literal_weights(tree, labels)
        for a in labels:
            assert sum(w for pair, w in weights.items() if a in pair) == 1
        assert sum(weights.values()) == Fraction(len(labels), 2)

        admissible = set()
        for a, neighbors in tree.items():
            for b in neighbors:
                if a >= b or len(tree[a]) == 1 or len(tree[b]) == 1:
                    continue
                for p, q in product(tree[a] - {b}, tree[b] - {a}):
                    swapped, _ = nni(tree, set(), a, b, p, q)
                    resulting = literal_splits(swapped, labels)
                    if mandatory <= resulting:
                        admissible.add(resulting)

        protected = set()
        original = score(tree)
        for change, move in legal_moves(tree, marks, matrix):
            changed, changed_marks = nni(tree, marks, *move)
            assert score(changed) - original == change
            protected.add(literal_splits(changed, labels))
            pending.append((changed, changed_marks))
        assert admissible == protected and len(protected) == 2 * ((4 - 3) + (5 - 3))
    assert len(visited) == 3 * 15

    out, _, objective = refine(scaffold, matrix, Fraction(1, 50))
    assert score(out) == objective
    assert mandatory <= literal_splits(out, labels)
    assert refine(scaffold, {}, Fraction(1, 50))[-1] == 0


def test_explicit_genes():
    labels = list(range(8))
    pairs = tuple(combinations(labels, 2))
    target = {(0, 3): -1, (4, 6): 2}
    permutations = [{x: field8_product(a, x) ^ b for x in labels}
                    for a in range(1, 8) for b in labels]
    ordered_pairs = set((i, j) for i in labels for j in labels if i != j)
    for i, j in ordered_pairs:
        assert Counter((perm[i], perm[j]) for perm in permutations) == dict.fromkeys(ordered_pairs, 1)
    assert permutations[0] == dict(zip(labels, labels))
    genes = []
    for positive, negative, coefficient in lift(8, target):
        if coefficient < 0:
            positive, negative = negative, positive
        orbit = [positive, *(relabel(negative, perm) for perm in permutations[1:])]
        for _ in range(abs(coefficient)):
            genes.extend(orbit)

    literal = {pair: Fraction(sum(literal_distance(gene, pair[0])[pair[1]] - 1
                                  for gene in genes), len(genes)) for pair in pairs}
    mean = mean_internodes(genes, labels)
    assert mean == literal
    offset = mean[0, 1]
    scale = Fraction(2 * (8 - 4) * (8 - 5), len(genes))
    assert all(mean[pair] == offset + scale * target.get(pair, 0) for pair in pairs)

    scaffold = {}
    for label in labels:
        connect(scaffold, 99, label)
    sample = genes[:len(permutations)]
    tree, _, value = refine_from_genes(scaffold, iter(sample), Fraction(1, 10))
    assert value == bme(tree, mean_internodes(sample, labels))
    for faulty in ([], [relabel(sample[0], {0: 99})]):
        try:
            refine_from_genes(scaffold, faulty, Fraction(1, 10))
        except ValueError:
            pass
        else:
            raise AssertionError("Expected an explicit list with the backbone labels")


def test_score_normalization():
    graph = [(2, 0), (1, 0), (2, 1)]
    scaffold, ports, matrix, penalty = maxcut_instance(3, graph)
    assert (scaffold, ports, matrix, penalty) == maxcut_instance(3, [(0, 2), (0, 1), (1, 2)])
    thresholds = list(range(len(graph) + 1))
    for size in thresholds:
        assert any(sum(state[a] != state[b] for a, b in graph) >= size
                   for state in product(range(2), repeat=3)) == any(
            bme(maxcut_refinement(scaffold, ports, state), matrix) <=
            Fraction(3 * penalty, 4) + Fraction(5 * len(graph) - size, 16)
            for state in product(range(3), repeat=3))
    for state in product(range(3), repeat=3):
        tree = maxcut_refinement(scaffold, ports, state)
        weights = literal_weights(tree, frozenset(range(16)))
        assert bme(tree, matrix) == sum(matrix.get(pair, 0) * w for pair, w in weights.items())
        translated = {pair: 29 + 3 * matrix.get(pair, 0) for pair in weights}
        assert bme(tree, translated) == 29 * 8 + 3 * bme(tree, matrix)


if __name__ == "__main__":
    test_mixed_backbone()
    test_explicit_genes()
    test_score_normalization()
    print("Mixed-degree split feasibility, materialized affine gene lists and cut thresholds passed.")
