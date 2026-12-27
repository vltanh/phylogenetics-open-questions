#!/usr/bin/env python3
"""Exact synthetic switching checks and optional finite normal-network census."""
import argparse
from functools import lru_cache
from itertools import combinations, product
import random
import json
from pathlib import Path
from reconstruct import (parents_of, triple, is_normal, near_status, lift, eligible,
                         reconstruct, solve, displayed_by_paths, candidates, cherries)

A, B, C, D = range(4)
ROOT, P, Q, V, T, S, U = range(-1, -8, -1)
CORE = {
    ROOT: {P, Q}, P: {A, V}, Q: {V, T}, V: {S}, T: {D, U},
    S: {B, U}, U: {C}, A: set(), B: set(), C: set(), D: set(),
}
SIGMA = {A: D, B: C, C: B, D: A}
STEM = None
SLOTS = (STEM, (ROOT, P), (ROOT, Q), (P, A), (P, V), (Q, V),
         (Q, T), (V, S), (T, D), (T, U), (S, B), (S, U), (U, C))
MATCHES = {
    STEM: STEM, (ROOT, P): (ROOT, Q), (ROOT, Q): (ROOT, P),
    (P, A): (T, A), (T, D): (P, D), (S, B): (U, B), (U, C): (S, C),
}
EXPECTED = (
    ('111111', '111111'), ('332333', '554555'), ('554555', '332333'),
    ('222333', '554544'), ('662333', '554566'), ('554767', '762733'),
    ('554545', '322333'), ('466323', '546562'), ('554544', '222333'),
    ('554546', '622333'), ('466223', '546462'), ('466623', '546662'),
    ('546462', '466223'),
)


def relabel(graph, labels):
    return {labels.get(v, v): {labels.get(w, w) for w in children}
            for v, children in graph.items()}


MIRROR = relabel(CORE, SIGMA)


def mirrored_slot(slot):
    if slot is STEM:
        return STEM
    v, w = slot
    return v, SIGMA.get(w, w)


def extend(core, lists):
    graph = {v: children.copy() for v, children in core.items()}
    vertex = min(graph) - 1
    for slot, leaves in lists.items():
        if not leaves:
            continue
        if slot is STEM:
            below = ROOT
        else:
            above, below = slot
            graph[above].remove(below)
            graph[above].add(vertex)
        for i, leaf in enumerate(leaves):
            continuation = below if i == len(leaves) - 1 else vertex - 1
            graph[vertex] = {leaf, continuation}
            graph[leaf] = set()
            vertex -= 1
    return graph


def displayed_triples(graph):
    """Switch one incoming arc per reticulation, then use LCA depths."""
    parents = parents_of(graph)
    old_leaves = sorted(v for v, children in graph.items() if not children)
    root, = (v for v in graph if not parents[v])
    branch_vertices = [v for v in graph if len(parents[v]) == 2]
    unique_parents = {v: next(iter(ps)) for v, ps in parents.items() if len(ps) == 1}
    result = set()
    for choices in product(*(parents[v] for v in branch_vertices)):
        pre = unique_parents | dict(zip(branch_vertices, choices))
        paths = {}
        for leaf in old_leaves:
            v = leaf
            path = [v]
            while v != root:
                v = pre[v]
                path.append(v)
            paths[leaf] = tuple(reversed(path))
        depths = {}
        for a, b in combinations(old_leaves, 2):
            depth = 0
            for v, w in zip(paths[a], paths[b]):
                if v != w:
                    break
                depth += 1
            depths[a, b] = depth
        for a, b, c in combinations(old_leaves, 3):
            possibilities = ((depths[a, b], (a, b, c)),
                             (depths[a, c], (a, c, b)),
                             (depths[b, c], (b, c, a)))
            depth, row = max(possibilities)
            assert sum(d == depth for d, _ in possibilities) == 1
            result.add(row)
    return frozenset(result)


def single_mask(core, slot):
    e = 4
    rows = displayed_triples(extend(core, {slot: [e]}))
    return ''.join(str((triple(x, y, e) in rows)
                       + 2 * (triple(x, e, y) in rows)
                       + 4 * (triple(y, e, x) in rows))
                   for x, y in combinations(range(4), 2))


def check_extensions():
    assert displayed_triples(CORE) == displayed_triples(MIRROR)
    assert len(displayed_triples(CORE)) == 8
    assert canonical(CORE) != canonical(MIRROR)
    left = {slot: single_mask(CORE, slot) for slot in SLOTS}
    right = {mirrored_slot(slot): single_mask(MIRROR, mirrored_slot(slot))
             for slot in SLOTS}
    assert tuple((left[slot], right[mirrored_slot(slot)]) for slot in SLOTS) == EXPECTED
    assert {(i, j) for i, j in product(left, right) if left[i] == right[j]} == set(MATCHES.items())
    rng = random.Random(20261204)
    for _ in range(125):
        ext = {slot: [] for slot in MATCHES}
        for label in range(4, rng.randint(8, 17)):
            ext[rng.choice(tuple(MATCHES))].append(label)
        for leaves in ext.values():
            rng.shuffle(leaves)
        mirrored = {MATCHES[slot]: leaves.copy() for slot, leaves in ext.items()}
        rows = displayed_triples(extend(CORE, ext))
        assert rows == displayed_triples(extend(MIRROR, mirrored))
        for slot, leaves in mirrored.items():
            if len(leaves) >= 2:
                leaves[:2] = reversed(leaves[:2])
                assert rows != displayed_triples(extend(MIRROR, mirrored))
                leaves[:2] = reversed(leaves[:2])
    # A non-singleton graft is a pendant substitution at a representative.
    one = extend(CORE, {(ROOT, P): [4, 5], (U, C): [6]})
    two = extend(MIRROR, {(ROOT, Q): [4, 5], (S, C): [6]})
    for graph in (one, two):
        graft_three(graph, 4, 7, 8)
        graft_three(graph, 6, 9, 10)
        assert is_normal(graph)
    assert displayed_triples(one) == displayed_triples(two)
    two = relabel(two, {4: 8, 8: 4})
    assert displayed_triples(one) != displayed_triples(two)
    print('PASS: slot profiles, pairings and tree extensions')


def graft_three(graph, anchor, x, y):
    parent, = (v for v, children in graph.items() if anchor in children)
    low = min(graph) - 1
    graph[parent].remove(anchor)
    graph[parent].add(low)
    graph[low] = {anchor, low - 1}
    graph[low - 1] = {x, y}
    graph[x] = set()
    graph[y] = set()


def canonical(graph):
    leaves = sorted(v for v, children in graph.items() if not children)
    index = {v: i for i, v in enumerate(leaves)}
    code = []
    remaining = set(graph) - set(leaves)
    while remaining:
        ready = sorted((tuple(sorted(index[c] for c in graph[v])), v)
                       for v in remaining if graph[v] <= index.keys())
        assert ready
        assert len({children for children, _ in ready}) == len(ready)
        for children, v in ready:
            index[v] = len(index)
            code.append(children)
        remaining.difference_update(v for _, v in ready)
    return len(leaves), tuple(code)


@lru_cache(None)
def enumerate_normal(n):
    if n == 2:
        return {-1: {0, 1}, 0: set(), 1: set()},
    found = {}
    for b in range(n):
        for lower in enumerate_normal(n - 1):
            labels = {u: u + 1 for u in lower if u >= b}
            renamed = relabel(lower, labels)
            reticulation_count = (len(lower) - 2 * (n - 1) + 1) // 2
            donors = [None]
            if reticulation_count < 2:
                donors.extend((u, v) for u, children in renamed.items() for v in children)
            for a in set(range(n)) - {b}:
                for donor in donors:
                    if donor is not None and donor[1] == a:
                        continue
                    new = lift(renamed, a, b, donor)
                    if is_normal(new):
                        found.setdefault(canonical(new), new)
    return tuple(found.values())


def run_census(max_n):
    expected = {3: (6, 6, 0), 4: (117, 69, 0),
                5: (3270, 1170, 120), 6: (93105, 30285, 4680)}
    targets = [extend(CORE, {slot: [4]}) for slot in [(V, S), (S, U)]]
    target_by_signature = {displayed_triples(g): canonical(g) for g in targets}
    assert len(target_by_signature) == 2
    for n in range(3, max_n + 1):
        graphs = enumerate_normal(n)
        seen = set()
        comparable_count = 0
        target_hits = 0
        for graph in graphs:
            comparable, noncomparable, stack = near_status(graph)
            rows = displayed_triples(graph) if n == 5 or not (noncomparable or stack) else None
            if n == 5 and rows in target_by_signature:
                assert canonical(graph) == target_by_signature[rows]
                target_hits += 1
            if noncomparable or stack:
                continue
            assert rows not in seen
            seen.add(rows)
            comparable_count += comparable
        assert (len(graphs), len(seen), comparable_count) == expected[n]
        if n == 5:
            assert target_hits == 2
        print(f'PASS: n={n}, {len(graphs)} networks, {len(seen)} eligible signatures, '
              f'{comparable_count} with comparable near-siblings', flush=True)


@lru_cache(None)
def unrestricted(n):
    """All labelled class members by reversing legal cherry reductions."""
    if n == 2:
        return enumerate_normal(2)
    found = {}
    for b in range(n):
        for lower in unrestricted(n-1):
            g = relabel(lower, {i: i+1 for i in range(b, n-1)})
            for a in set(range(n)) - {b}:
                for donor in [None] + [(u, v) for u in g for v in g[u] if v != a]:
                    h = lift(g, a, b, donor)
                    if eligible(h):
                        found[canonical(h)] = h
    return tuple(found.values())


def graph_answers(graph):
    parents = parents_of(graph)
    labels = {x for x in graph if not graph[x]}
    leaves = {x: next(iter(parents[x])) for x in labels}
    simple = {(a, b) for a, b in combinations(sorted(labels), 2) if leaves[a] == leaves[b]}
    oriented = set()
    for b, r in leaves.items():
        if len(parents[r]) != 2:
            continue
        for p in parents[r]:
            a, = graph[p] - {r}
            if a not in labels:
                continue
            q, = parents[r] - {p}
            # Intersection of ancestor sets over every root path.
            dominators = {}
            remaining = set(graph)
            while remaining:
                for v in list(remaining):
                    if parents[v] <= dominators.keys():
                        dom = set.intersection(*(dominators[k] for k in parents[v])) if parents[v] else set()
                        dominators[v] = dom | {v}
                        remaining.remove(v)
            oriented.add((a, b, frozenset(x for x in labels if q in dominators[x])))
    return simple, oriented


def check_table_image(all_rows):
    labels = set(range(4))
    choices = [triple(x, y, z) for x, y in combinations(labels, 2) for z in labels - {x, y}]
    for bits in product((False, True), repeat=len(choices)):
        rows = frozenset(row for row, keep in zip(choices, bits) if keep)
        try:
            got = solve(labels, rows)
        except ValueError:
            assert rows not in all_rows
        else:
            assert all_rows[rows] == canonical(got)


def chain(k):
    """Binary normal network on 2k+1 leaves with a chain of k reticulations."""
    assert k >= 1
    graph = {i: set() for i in range(2*k+1)}
    graph[-1] = {-4*k, -4*k-1}
    for i in range(1, k+1):
        p = -4*i
        q, r, t = p-1, p-2, p-3
        graph[p] = {p+4 if i > 1 else 0, r}
        graph[q] = {1+i, r}
        graph[r] = {t if i > 1 else 1}
        if i > 1:
            graph[t] = {q+4, k+i}
    return graph


def check_chains():
    for k in range(1, 10):
        graph = chain(k)
        assert eligible(graph) and near_status(graph) == (k > 1, False, False)
        rows = displayed_triples(graph)
        assert displayed_by_paths(graph) == rows
        assert canonical(solve(set(range(2*k+1)), rows)) == canonical(graph)


def check_reconstruction(max_n):
    check_chains()
    assert solve({3}, []) == {3: set()}
    assert solve({1, 9}, []) == {-1: {1, 9}, 1: set(), 9: set()}
    for sample in ({"labels": [0, 0], "triples": []},
                   {"labels": [1, 2, 3], "triples": [[1, 2, 2]]},
                   {"labels": [1, 2, 3], "triples": [[1, 2, 4]]},
                   {"labels": [], "triples": []}):
        try:
            reconstruct(sample)
        except ValueError:
            continue
        raise AssertionError(sample)
    example = json.loads(Path(__file__).with_name('example.json').read_text())
    graph = extend(CORE, {(V, S): [4]})
    assert frozenset(map(tuple, example["triples"])) == displayed_triples(graph)
    assert canonical(solve(example["labels"], example["triples"])) == canonical(graph)
    for e in [(V, S), (S, U)]:
        for n in range(5, 10):
            g = extend(CORE, {e: list(range(4, n))})
            assert near_status(g) == (True, False, False)
            assert canonical(solve(set(range(n)), displayed_triples(g))) == canonical(g)
    expected = {3: (6, 0), 4: (69, 0), 5: (1170, 120), 6: (30645, 5040)}
    for n in range(3, max(max_n, 4)+1):
        labels = set(range(n))
        count = 0
        seen = {}
        for g in unrestricted(n):
            rows = displayed_triples(g)
            code = canonical(g)
            assert rows not in seen
            seen[rows] = code
            count += near_status(g)[0]
            assert (set(cherries(labels, rows)), set(candidates(labels, rows))) == graph_answers(g)
            assert displayed_by_paths(g) == rows
            assert canonical(solve(labels, rows)) == code
        if n == 4:
            check_table_image(seen)
        if n in expected:
            assert (len(seen), count) == expected[n]
        print(f"PASS: n={n}, all eligible={len(seen)}, with comparable near-siblings={count}", flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--census', type=int, choices=range(3, 7))
    args = parser.parse_args()
    check_extensions()
    check_reconstruction(args.census or 5)
    if args.census:
        run_census(args.census)
