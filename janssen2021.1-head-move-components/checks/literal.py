#!/usr/bin/env python3
"""Independent finite checks of literal fresh-vertex surgery and patch formulas.

The input is a directed edge set. The procedural implementation allocates a
fresh vertex, then suppresses the old head and renames the fresh vertex. It does
not call the coordinate checker or its head-move implementation.
"""
from itertools import product, permutations
from pathlib import Path
import json
import random

U, P, V, H, A, B = range(6)
VERTICES = tuple(range(6))


def fresh_procedure(edges, u, v, p, h, a, b):
    fresh = max({x for e in edges for x in e} | {u, v, p, h, a, b}) + 1
    out = set(edges) - {(u, v)}
    out.discard((a, b))
    out.update({(a, fresh), (fresh, b)})
    out = {(x, y) for x, y in out if x != v and y != v}
    out.update({(p, h), (u, fresh)})
    rename = lambda x: v if x == fresh else x
    return {(rename(x), rename(y)) for x, y in out}


def rewire(edges, u, v, p, h, a, b):
    return (set(edges) - {(u, v), (p, v), (v, h), (a, b)} |
            {(p, h), (u, v), (a, v), (v, b)})


def degrees(edges, vertices=VERTICES):
    return {x: (sum(y == x for _, y in edges), sum(y == x for y, _ in edges))
            for x in vertices}


def acyclic(edges):
    vertices = {x for e in edges for x in e}
    remaining = set(vertices)
    while remaining:
        zero = {x for x in remaining if not any(y == x and z in remaining for z, y in edges)}
        if not zero:
            return False
        remaining -= zero
    return True


def radius(edges, u, v, a, b):
    z = max({x for e in edges for x in e} | {u, v, a, b}) + 1
    temp = set(edges) - {(u, v), (a, b)} | {(a, z), (z, b)}
    adjacent = lambda x: {q if p == x else p for p, q in temp if p == x or q == x}
    return z in adjacent(v) or any(z in adjacent(w) for w in adjacent(v))


def contexts(allowed, count, seed):
    rng = random.Random(seed)
    masks = {0, (1 << len(allowed)) - 1}
    masks.update(1 << k for k in range(len(allowed)))
    masks.update(((1 << len(allowed)) - 1) ^ (1 << k) for k in range(len(allowed)))
    while len(masks) < count:
        masks.add(rng.randrange(1 << len(allowed)))
    for mask in sorted(masks):
        yield {e for i, e in enumerate(allowed) if mask >> i & 1}


def main():
    split_old = {(U, V), (P, V), (V, H), (H, A), (H, B)}
    split_new = {(U, V), (P, H), (H, V), (H, A), (V, B)}
    swap_old = {(U, V), (P, V), (P, A), (V, H)}
    swap_new = {(U, V), (P, V), (P, H), (V, A)}
    split_allowed = list(product((U, P, A, B), repeat=2))
    swap_allowed = list(product((U, H, A, B), (U, P, H, A, B)))
    checked = {}
    for name, allowed, old, new, target in [
        ('split', split_allowed, split_old, split_new, (H, B)),
        ('swap', swap_allowed, swap_old, swap_new, (P, A)),
    ]:
        n = 0
        for background in contexts(allowed, 8192, 205 if name == 'split' else 206):
            before, after = background | old, background | new
            assert fresh_procedure(before, U, V, P, H, *target) == after
            assert rewire(before, U, V, P, H, *target) == after
            assert degrees(before) == degrees(after)
            assert radius(before, U, V, *target)
            changed_sources = {P, V, H} if name == 'split' else {P, V}
            assert {(x, y) for x, y in before if x not in changed_sources} == {
                (x, y) for x, y in after if x not in changed_sources}
            n += 1
        checked[name + '_contexts'] = n
    # Every acyclic split background on the four boundary vertices is captured
    # by a linear order with U,P preceding A,B. Enumerate all such backgrounds.
    ranked_backgrounds = set()
    for upper in permutations((U, P)):
        for lower in permutations((A, B)):
            order = upper + lower
            allowed = [(x, y) for i, x in enumerate(order) for y in order[i + 1:]]
            for mask in range(1 << len(allowed)):
                ranked_backgrounds.add(frozenset(e for i, e in enumerate(allowed) if mask >> i & 1))
    for background in ranked_backgrounds:
        before, after = set(background) | split_old, set(background) | split_new
        assert acyclic(before) and acyclic(after)
    checked['all_acyclic_six_vertex_split_contexts'] = len(ranked_backgrounds)
    # Radius equivalence and fresh-vertex identity without a coordinate model.
    allowed = list(product((U, P, H, A, B), repeat=2))
    radius_checks = surgery_checks = 0
    for background in contexts(allowed, 256, 207):
        edges = background | {(U, V), (P, V), (V, H)}
        for a, b in product(VERTICES, repeat=2):
            expected = bool({V, P, H} & {a, b})
            assert radius(edges, U, V, a, b) == expected
            radius_checks += 1
            if a != V and b != V:
                assert fresh_procedure(edges, U, V, P, H, a, b) == rewire(edges, U, V, P, H, a, b)
                surgery_checks += 1
    checked['raw_radius_equivalences'] = radius_checks
    checked['raw_fresh_vertex_identities'] = surgery_checks
    # A valid binary tier-one network where p is the cycle top. An unguarded
    # side swap creates v -> a -> u -> v, so the ranking hypothesis matters.
    leaf_a, leaf_b = 6, 7
    before = {(B, P), (P, V), (P, A), (A, U), (A, leaf_a),
              (U, V), (U, leaf_b), (V, H)}
    assert acyclic(before)
    deg = degrees(before, range(8))
    assert deg[B] == (0, 1) and deg[V] == (2, 1)
    assert all(deg[x] == (1, 2) for x in (P, A, U))
    assert all(deg[x] == (1, 0) for x in (H, leaf_a, leaf_b))
    after = fresh_procedure(before, U, V, P, H, P, A)
    assert not acyclic(after)
    checked['unguarded_swap_counterexample_detected'] = True
    receipt = {'status': 'passed', 'compiled': False, 'checks': checked}
    Path(__file__).with_name('literal-results.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
