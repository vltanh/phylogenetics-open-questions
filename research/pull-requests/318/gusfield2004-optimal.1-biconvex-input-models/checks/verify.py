#!/usr/bin/env python3
"""Independent finite checks; no Lean invocation or proof-by-testing claim."""
from fractions import Fraction
from itertools import permutations, product
import json


def cover_graph(p, q, inserted=None):
    edges = {(i, j) for i in range(p + 1) for j in range(q + 1) if i == 0 or j == 0}
    if inserted is not None:
        i, j = inserted
        edges.add((i + 1, j + 1))
    return p + 1, q + 1, edges


def recognition_graph(p, q, inserted=None):
    # Independent edge-list construction of a double broom of length five.
    edges = {(i, 0) for i in range(p)} | {(p, 0), (p, 1), (p + 1, 1)}
    edges |= {(p + 1, j + 2) for j in range(q)}
    if inserted is not None:
        i, j = inserted
        edges.add((i, j + 2))
    return p + 2, q + 2, edges


def connected(n, m, edges):
    seen = {0}
    while True:
        nxt = seen | {n + j for i, j in edges if i in seen} | {i for i, j in edges if n + j in seen}
        if nxt == seen:
            return len(seen) == n + m
        seen = nxt


def one_side_consecutive(n, m, edges):
    for order in permutations(range(m)):
        valid = True
        for i in range(n):
            positions = [k for k, j in enumerate(order) if (i, j) in edges]
            if positions and positions[-1] - positions[0] + 1 != len(positions):
                valid = False
                break
        if valid:
            return True
    return False


def biconvex(n, m, edges):
    return one_side_consecutive(n, m, edges) and one_side_consecutive(m, n, {(j, i) for i, j in edges})


def chain(n, m, edges):
    neighborhoods = [{j for j in range(m) if (i, j) in edges} for i in range(n)]
    return all(a <= b or b <= a for a in neighborhoods for b in neighborhoods)


def min_cover(n, m, edges):
    # Enumerate a left-side choice; the right-side completion is then forced.
    best = n + m
    for mask in range(1 << n):
        right = {j for i, j in edges if not (mask >> i) & 1}
        best = min(best, mask.bit_count() + len(right))
    return best


def evaluate(tree, oracle):
    queries = []
    while len(tree) == 3:
        cell, zero, one = tree
        queries.append(cell)
        tree = one if oracle[cell] else zero
    return tree[0], queries


def small_trees(depth, cells=2):
    trees = [(False,), (True,)]
    if depth:
        previous = small_trees(depth - 1, cells)
        trees += [(c, z, o) for c in range(cells) for z in previous for o in previous]
    return trees


def main():
    counts = {"cover_graphs": 0, "recognition_graphs": 0, "exact_optimum_checks": 0,
              "adaptive_couplings": 0, "randomized_mixtures": 0}
    for p, q in product(range(2, 5), repeat=2):
        base = cover_graph(p, q)
        assert connected(*base) and biconvex(*base) and chain(*base)
        assert len(base[2]) == p + q + 1 and min_cover(*base) == 2
        counts["cover_graphs"] += 1
        counts["exact_optimum_checks"] += 1
        for i, j in product(range(p), range(q)):
            changed = cover_graph(p, q, (i, j))
            assert connected(*changed) and biconvex(*changed) and chain(*changed)
            assert min_cover(*changed) == 3
            assert changed[2] ^ base[2] == {(i + 1, j + 1)}
            counts["cover_graphs"] += 1
            counts["exact_optimum_checks"] += 1
    for p, q in product(range(1, 5), repeat=2):
        base = recognition_graph(p, q)
        assert connected(*base) and biconvex(*base)
        assert len(base[2]) == p + q + 3
        counts["recognition_graphs"] += 1
        for i, j in product(range(p), range(q)):
            changed = recognition_graph(p, q, (i, j))
            assert connected(*changed) and not biconvex(*changed)
            assert changed[2] ^ base[2] == {(i, j + 2)}
            counts["recognition_graphs"] += 1

    trees = small_trees(2)
    all_inputs = list(product((False, True), repeat=2))
    outputs = {(k, x): evaluate(t, x) for k, t in enumerate(trees) for x in all_inputs}
    for k in range(len(trees)):
        for x, y in product(all_inputs, repeat=2):
            answer, path = outputs[k, x]
            if all(x[c] == y[c] for c in path):
                assert outputs[k, y] == (answer, path)
            counts["adaptive_couplings"] += 1
    base = (False, False)
    inputs = (base, (True, False), (False, True))
    required = (False, True, True)
    errors = [[int(outputs[k, x][0] != a) for x, a in zip(inputs, required)] for k in range(len(trees))]
    qcounts = [len(outputs[k, base][1]) for k in range(len(trees))]
    for i, j in product(range(len(trees)), repeat=2):
        for w in (Fraction(1, 4), Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(3, 4)):
            epsilon = max(w * errors[i][k] + (1 - w) * errors[j][k] for k in range(3))
            queries = w * qcounts[i] + (1 - w) * qcounts[j]
            assert queries >= (1 - 2 * epsilon) * 2
            counts["randomized_mixtures"] += 1
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    main()
