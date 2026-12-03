#!/usr/bin/env python3
"""Check the exact NNI identity, cut scores and integer gene-mean lift."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from constrained_bme import (
    bme, connect, edge, expand, internode_matrix, legal_moves,
    maxcut_instance, maxcut_refinement, nni, refine, splits,
)


def caterpillar(n):
    tree = {}
    for v in range(n, 2 * n - 3):
        connect(tree, v, v + 1)
    for a in range(n):
        connect(tree, a, min(max(n, n + a - 1), 2 * n - 3))
    return tree


def relabel(tree, labels):
    return {labels.get(v, v): {labels.get(w, w) for w in neighbors}
            for v, neighbors in tree.items()}


def shape_difference(n):
    # The four sides have sizes 1, 2, 1, n-4. A and C are singleton sides.
    tree = {}
    a, b, cherry, rest = range(n, n + 4)
    connect(tree, a, b)
    connect(tree, a, 0)
    connect(tree, a, cherry)
    connect(tree, cherry, 1)
    connect(tree, cherry, 2)
    connect(tree, b, 3)
    attach_rooted_caterpillar(tree, b, tuple(range(4, n)), rest)
    changed, _ = nni(tree, set(), a, b, cherry, 3)
    return tree, changed


def attach_rooted_caterpillar(tree, parent, taxa, root):
    while len(taxa) > 2:
        connect(tree, parent, root)
        connect(tree, root, taxa[0])
        parent, taxa, root = root, taxa[1:], root + 1
    connect(tree, parent, root)
    for leaf in taxa:
        connect(tree, root, leaf)


def row_difference(n, i, j):
    tree = caterpillar(n)
    old = (0, 2, *tuple(k for k in range(n) if k not in (0, 2)))
    new = (i, j, *tuple(k for k in range(n) if k not in (i, j)))
    tree = relabel(tree, dict(zip(old, new)))
    return tree, relabel(tree, {i: j, j: i})


def cycle_difference(n, a, b, c, d):
    # Positive tree has the ac and bd cherries, so its ab and cd entries are larger.
    tree = {}
    root, c1, c2, rest = range(n, n + 4)
    for x, y in ((root, c1), (root, c2), (c1, a), (c1, c), (c2, b), (c2, d)):
        connect(tree, x, y)
    others = tuple(k for k in range(n) if k not in (a, b, c, d))
    attach_rooted_caterpillar(tree, root, others, rest)
    return tree, relabel(tree, {b: c, c: b})


def accumulate(matrix, tree, factor):
    for pair, value in internode_matrix(tree).items():
        matrix[pair] += factor * value


def lift(n, target):
    """Return signed template differences summing to 2(n-4)(n-5) target."""
    row_factor, sum_factor = n - 4, n - 5
    terms = []

    def add(pair, coefficient):
        if coefficient:
            terms.append((*pair, coefficient))

    shape = shape_difference(n)
    total = sum(target.values())
    work = Counter({pair: sum_factor * value for pair, value in target.items()})
    accumulate(work, shape[0], -total)
    accumulate(work, shape[1], total)
    assert sum(work.values()) == 0
    add(shape, 2 * row_factor * total)
    row_sums = Counter()
    for (i, j), value in work.items():
        row_sums[i] += value
        row_sums[j] += value
    work = Counter({pair: row_factor * value for pair, value in work.items()})
    for i in range(n - 1):
        pair = row_difference(n, i, n - 1)
        accumulation = row_sums[i]
        add(pair, 2 * accumulation)
        accumulate(work, pair[0], -accumulation)
        accumulate(work, pair[1], accumulation)
    rows = Counter()
    for (i, j), value in work.items():
        rows[i] += value
        rows[j] += value
    assert set(rows.values()) == {0}
    p, q = n - 2, n - 1

    def subtract_cycle(a, b, c, d, amount):
        add(cycle_difference(n, a, b, c, d), amount)
        for i, j, sign in ((a, b, -1), (c, d, -1), (a, c, 1), (b, d, 1)):
            work[edge(i, j)] += sign * amount

    for i, j in combinations(range(p), 2):
        subtract_cycle(i, j, p, q, work[i, j])
    for i in range(1, p):
        subtract_cycle(i, p, q, 0, work[i, p])
    assert not any(work.values())
    return terms


def field8_product(a, b):
    """GF(8) multiplication modulo x^3+x+1."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 11
    return result


def check_lift():
    rng = Random(93)
    for n in (6, 7, 8, 12, 16):
        pairs = list(combinations(range(n), 2))
        targets = [{pair: rng.randrange(-10, 10) for pair in pairs} for _ in range(4)]
        if n == 16:
            _, _, reduction, _ = maxcut_instance(3, [(0, 1), (0, 2), (1, 2)])
            targets.append(reduction)
        for target in targets:
            terms = lift(n, target)
            result = Counter()
            for plus, minus, coefficient in terms:
                accumulate(result, plus, coefficient)
                accumulate(result, minus, -coefficient)
            factor = 2*(n-4)*(n-5)
            assert all(result[pair] == factor*target.get(pair, 0) for pair in pairs)
    plus, minus = shape_difference(8)
    total = Counter()
    for a in range(1, 8):
        for b in range(8):
            perm = {x: field8_product(a, x) ^ b for x in range(8)}
            accumulate(total, relabel(minus, perm), 1)
    assert len(set(total.values())) == 1
    base = next(iter(total.values()))
    accumulate(total, minus, -1)
    accumulate(total, plus, 1)
    assert all(total[pair] == base + value - internode_matrix(minus)[pair]
               for pair, value in internode_matrix(plus).items())
    return 21


def check_cut():
    cases = 0
    for n in (3, 4):
        eligible = tuple(combinations(range(n), 2))
        for included in product((False, True), repeat=len(eligible)):
            graph = [pair for pair, take in zip(eligible, included) if take]
            scaffold, ports, matrix, penalty = maxcut_instance(n, graph)
            all_scores = []
            good_scores = []
            for state in product(range(3), repeat=n):
                tree = maxcut_refinement(scaffold, ports, state)
                current = bme(tree, matrix)
                if 2 not in state:
                    cut = sum(state[i] != state[j] for i, j in graph)
                    assert current == Fraction(n*penalty, 4) + Fraction(5*len(graph)-cut, 16)
                    good_scores.append(current)
                else:
                    for change, value in enumerate(state):
                        if value == 2:
                            good = (*state[:change], 0, *state[change+1:])
                            assert bme(maxcut_refinement(scaffold, ports, good), matrix) < current
                all_scores.append(current)
                cases += 1
            assert min(all_scores) == min(good_scores)
    return cases


def check_nni():
    rng = Random(31)
    scaffold, _, _, _ = maxcut_instance(4, [])
    original = splits(scaffold)
    tree, protected = expand(scaffold)
    matrix = {pair: rng.randrange(100) for pair in internode_matrix(tree)}
    checked = 0
    for _ in range(50):
        moves = list(legal_moves(tree, protected, matrix))
        assert len(moves) == 8
        current = bme(tree, matrix)
        for gain, move in moves:
            new_tree, new_marks = nni(tree, protected, *move)
            assert bme(new_tree, matrix) - current == gain
            assert original <= splits(new_tree)
            assert len(new_marks) == len(protected)
            checked += 1
        _, move = rng.choice(moves)
        tree, protected = nni(tree, protected, *move)
    tree, protected, score = refine(scaffold, matrix, Fraction(1, 50))
    assert score == bme(tree, matrix)
    assert all(change >= -score/50 for change, _ in legal_moves(tree, protected, matrix))
    return checked


if __name__ == '__main__':
    print({'BNNI_moves': check_nni(), 'cut_scores': check_cut(), 'gene_lift_targets': check_lift()})
