#!/usr/bin/env python3
"""Exact integer certificates for all true-shape/candidate pairs through nine taxa."""

from fractions import Fraction
from itertools import combinations
from math import prod


def join(tree, u, v):
    tree.setdefault(u, set()).add(v)
    tree.setdefault(v, set()).add(u)


def remove(tree, u, v):
    tree[u].remove(v)
    tree[v].remove(u)


def edges(tree):
    return [(u, v) for u in tree for v in tree[u] if u < v]


def copy(tree):
    return {u: set(neighbors) for u, neighbors in tree.items()}


def masses(tree, n):
    """2^(n-2) times the Pauplin coefficients, ordered by the leaf pairs."""
    answer = []
    for u in range(n):
        distances = {u: 0}
        todo = [u]
        while todo:
            here = todo.pop()
            for there in tree[here] - distances.keys():
                distances[there] = distances[here] + 1
                todo.append(there)
        answer.extend(1 << (n - 1 - distances[v]) for v in range(u + 1, n))
    return tuple(answer)


def split_masks(tree, n):
    """Record the sides avoiding taxon zero of all nontrivial edge splits."""
    result = []

    def visit(u, parent):
        if u >= 0:
            return 1 << u
        side = 0
        for v in tree[u] - {parent}:
            side |= visit(v, u)
        if side.bit_count() < n - 1:
            result.append(side)
        return side

    visit(next(iter(tree[0])), 0)
    return tuple(sorted(result))


def shape(tree):
    """Canonical unlabeled shape by allowing the root to be any internal vertex."""
    def walk(u, parent):
        if u >= 0:
            return '*'
        return '(' + ''.join(sorted(walk(v, u) for v in tree[u] if v != parent)) + ')'

    return min(walk(u, None) for u in tree if u < 0)


def binary_trees(n):
    """Each insertion history is forced by deletion of the largest leaf."""
    trees = [{-1: {0, 1, 2}, 0: {-1}, 1: {-1}, 2: {-1}}]
    for leaf in range(3, n):
        fresh = 1 - leaf
        new_trees = []
        for before in trees:
            for u, v in edges(before):
                after = copy(before)
                remove(after, u, v)
                for w in (u, v, leaf):
                    join(after, fresh, w)
                new_trees.append(after)
        trees = new_trees
    return trees


def spr_neighbors(tree):
    """Prune either side of an edge, suppress the old attachment, then regraft."""
    for a, b in edges(tree):
        for keep, move in ((a, b), (b, a)):
            if keep >= 0:
                continue
            remaining = {keep}
            stack = [keep]
            while stack:
                u = stack.pop()
                for v in tree[u] - remaining - {move}:
                    remaining.add(v)
                    stack.append(v)
            u, v = sorted(tree[keep] - {move})
            base = copy(tree)
            for other in (u, v, move):
                remove(base, keep, other)
            join(base, u, v)
            for i, j in edges(base):
                if i not in remaining or j not in remaining or (i, j) == (u, v):
                    continue
                result = copy(base)
                remove(result, i, j)
                for other in (i, j, move):
                    join(result, keep, other)
                yield result


def verify_small(n):
    trees = binary_trees(n)
    split_to_cost = {split_masks(tree, n): masses(tree, n) for tree in trees}
    assert len(split_to_cost) == len(trees) == prod(range(1, 2*n - 4, 2))
    representatives = {}
    for tree in trees:
        representatives.setdefault(shape(tree), split_masks(tree, n))
    expected = {4: 1, 5: 1, 6: 2, 7: 2, 8: 4, 9: 6}
    assert len(representatives) == expected[n]
    pairs = list(combinations(range(n), 2))
    cuts = {mask: [i for i, (u, v) in enumerate(pairs) if ((mask >> u) ^ (mask >> v)) & 1]
            for true in representatives.values() for mask in true}
    split_scores = {signature: {mask: sum(weights[i] for i in cut) for mask, cut in cuts.items()}
                    for signature, weights in split_to_cost.items()}
    checked = 0
    for tree in trees:
        signature = split_masks(tree, n)
        source = split_to_cost[signature]
        pending = {s for s in representatives.values() if s != signature}
        old_scores = split_scores[signature]
        for neighbor in spr_neighbors(tree):
            if not pending:
                break
            other = split_masks(neighbor, n)
            new_scores = split_scores[other]
            target = split_to_cost[other]
            norm = sum(abs(a - b) for a, b in zip(source, target))
            if norm == 0:
                continue
            finished = set()
            for true in pending:
                gains = [old_scores[mask] - new_scores[mask] for mask in true]
                if all(gain >= 0 for gain in gains) and 2 * sum(gains) >= norm:
                    checked += 1
                    finished.add(true)
            pending.difference_update(finished)
        assert not pending, (n, signature, pending)
    assert checked == len(representatives) * (len(trees) - 1)
    return checked


def witness(k):
    """Construct the path move and a unit-internal-length true metric sharp for it."""
    n = k + 3
    start = {}
    for i in range(k + 1):
        join(start, -(i + 1), i + 2)
        if i:
            join(start, -i, -(i + 1))
    join(start, 0, -1)
    join(start, 1, -(k + 1))
    moved = copy(start)
    for v in (0, 2, -2):
        remove(moved, -1, v)
    join(moved, -2, 2)
    remove(moved, 1, -(k + 1))
    for v in (0, 1, -(k + 1)):
        join(moved, -1, v)
    truth = {}
    for u, v in ((0, -1), (1, -1), (-1, -2), (2, -2)):
        join(truth, u, v)
    prev = -2
    for leaf in range(3, n - 1):
        v = -(leaf)
        join(truth, prev, v)
        join(truth, leaf, v)
        prev = v
    join(truth, prev, n - 1)
    return start, moved, truth


def verify_path(k):
    n = k + 3
    start, moved, truth = witness(k)
    target = split_masks(moved, n)
    assert any(split_masks(other, n) == target for other in spr_neighbors(start))
    scale = 1 << (n - 2)
    delta = [Fraction(a - b, scale) for a, b in zip(masses(start, n), masses(moved, n))]
    a = (1 - Fraction(1, 2**k)) / 2
    g = sum(Fraction(1, 2**(k-i+2)) - Fraction(1, 2**(i+1))
            for i in range(1, k+1) if 2*i > k+1)
    assert g == (1 - Fraction(1, 2**(k//2))) * (1 - Fraction(1, 2**((k+1)//2))) / 2
    assert sum(abs(x) for x in delta) == 2*(2*a + g)
    masks = split_masks(truth, n)
    # All pendant lengths two, which cancel in the score difference.
    additive = [4 + sum(((s >> u) ^ (s >> v)) & 1 for s in masks)
                for u, v in combinations(range(n), 2)]
    assert sum(w*d for w, d in zip(delta, additive)) == 2*a
    error = a/(2*a + g)
    perturbed = [d - (1 if w > 0 else -1 if w < 0 else 0)*error for w, d in zip(delta, additive)]
    assert sum(w*d for w, d in zip(delta, perturbed)) == 0
    if k >= 4:
        # Reverse the path to move the other endpoint into the cherry.
        def flip(v):
            if v < 0:
                return v
            return 1-v if v < 2 else n+1-v

        reverse = {flip(u): {flip(v) for v in sides} for u, sides in moved.items()}
        target = split_masks(reverse, n)
        assert any(split_masks(other, n) == target for other in spr_neighbors(start))
        eta = [Fraction(x-y, scale) for x, y in zip(masses(start, n), masses(reverse, n))]
        pairs = list(combinations(range(n), 2))
        i = (k+1)//2+1
        p = pairs.index((0, i+2))
        q = pairs.index((1, k-i+2))
        c = Fraction(1, 2**(i+2))
        assert delta[p] <= -c and eta[p] == c
        assert delta[q] == c and eta[q] <= -c
        assert sum(abs(x+y) for x, y in zip(delta, eta)) <= 4*(2*a+g-c)
        assert sum(x*y for x, y in zip(eta, additive)) >= 2*a
        assert min(Fraction(7, 17), a/(2*a+g-c)) > error
    return error


if __name__ == '__main__':
    exact = {n: verify_small(n) for n in range(4, 10)}
    path = [verify_path(k) for k in range(1, 41)]
    assert all(Fraction(1, 3) < bound <= Fraction(1, 2) for bound in path)
    assert sorted(path, reverse=True) == path
    print({'exact_tree_pairs': exact, 'sharp_path_examples': len(path)})
