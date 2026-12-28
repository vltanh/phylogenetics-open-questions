#!/usr/bin/env python3
"""Rational checks of sparse likelihood against full-tree and origin oracles."""
import itertools
import random
from fractions import Fraction as F
from sparse_indel import Node, SparseIndel


def make_tree(rng, leaves, d=2, deterministic=False):
    nodes = {}
    next_id = 0

    def kernel():
        if deterministic:
            return tuple(tuple(F(i == j) for j in range(d)) for i in range(d))
        rows = []
        for _ in range(d):
            weights = [rng.randrange(4) for _ in range(d + 1)]
            if not sum(weights):
                weights[-1] = 1
            rows.append(tuple(F(x, sum(weights)) for x in weights[:-1]))
        return tuple(rows)

    def build(n, incoming=None):
        nonlocal next_id
        v = next_id
        next_id += 1
        birth = tuple(F(rng.randrange(4), 3) for _ in range(d))
        if n == 1:
            nodes[v] = Node(birth, (), incoming)
        else:
            left_n = rng.randrange(1, n)
            a = build(left_n, kernel())
            b = build(n - left_n, kernel())
            nodes[v] = Node(birth, (a, b), incoming)
        return v

    root = build(leaves)
    return SparseIndel(nodes, root)


def verify():
    rng = random.Random(20261129)
    checked, normalizers = 0, 0
    # Exhaust all 3^n column patterns for small, nonstationary 2-state trees.
    for n in range(1, 5):
        for _ in range(5):
            model = make_tree(rng, n)
            total = F(0)
            for pattern in itertools.product((-1, 0, 1), repeat=n):
                observed = {v: s for v, s in zip(model.leaves, pattern) if s >= 0}
                dense = model.dense(observed)
                assert dense == model.origin_oracle(observed)
                if observed:
                    sparse, size = model.query(observed)
                    assert sparse == dense
                    assert size == 2 * len(observed) - 1
                    assert model.query_matrix_products <= (size - 1) * model.levels
                    total += sparse
                    checked += 1
            assert total == model.visible_intensity
            normalizers += 1

    # More shapes, different alphabet dimensions, singular/zero kernels included.
    for _ in range(60):
        n = rng.randrange(2, 11)
        model = make_tree(rng, n, d=rng.randrange(2, 5))
        for _ in range(8):
            k = rng.randrange(1, n + 1)
            observed = {v: rng.randrange(model.d) for v in rng.sample(model.leaves, k)}
            value, size = model.query(observed)
            assert value == model.dense(observed) == model.origin_oracle(observed)
            assert size == 2 * k - 1
            assert model.query_matrix_products <= (size - 1) * model.levels
            checked += 1

    # No deletions and zero-length edges cause zero all-gap factors. No division
    # or matrix inverse is used; these remain valid and often have zero intensity.
    model = make_tree(rng, 24, deterministic=True)
    for k in (1, 2, 5, 24):
        observed = {v: 0 for v in model.leaves[:k]}
        assert model.query(observed)[0] == model.dense(observed)
        checked += 1

    # Sparse query size depends on support, not the full number of leaves.
    model = make_tree(rng, 128, deterministic=True)
    observed = {v: 0 for v in model.leaves[::32]}
    value, size = model.query(observed)
    assert value == model.dense(observed) and size == 7
    print(f"PASS: {checked} exact nonempty-column comparisons; "
          f"{normalizers} exhaustive visible-intensity checks.")
    print(f"Sparse example: 128 leaves, 255 tree nodes, 4 observed residues, "
          f"{size} virtual nodes, {model.query_matrix_products} matrix products.")


if __name__ == '__main__':
    verify()
