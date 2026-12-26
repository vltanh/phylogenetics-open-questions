#!/usr/bin/env python3
"""Independent literal-tree, AAF-partition, and LTS checks (not Lean checking)."""
import importlib.util
import itertools
import json
import random
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("solve", ROOT / "algorithm/solve.py")
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


def tree(order):
    if len(order) == 1:
        return order[0]
    return (order[0], tree(order[1:]))


def restrict(t, selected):
    if not isinstance(t, tuple):
        return t if t in selected else None
    a, b = (restrict(c, selected) for c in t)
    if a is None:
        return b
    if b is None:
        return a
    return tuple(sorted((a, b), key=repr))


def brute_mast(p, q):
    tp, tq = tree(p), tree(q)
    best = 0
    for mask in range(1 << len(p)):
        s = {p[i] for i in range(len(p)) if (mask >> i) & 1}
        if restrict(tp, s) == restrict(tq, s):
            best = max(best, len(s))
    return best


def partitions(items):
    if not items:
        yield []
        return
    x, *rest = items
    for blocks in partitions(rest):
        yield [{x}] + blocks
        for i in range(len(blocks)):
            yield blocks[:i] + [blocks[i] | {x}] + blocks[i + 1:]


def literal_forest_data(order, blocks):
    """Minimal connecting subgraphs in an explicit augmented caterpillar."""
    n = len(order)
    leaf_nodes = {x: ("leaf", x) for x in order}
    parent = {}
    for i in range(n - 2):
        parent[("spine", i + 1)] = ("spine", i)
    for i, x in enumerate(order):
        parent[leaf_nodes[x]] = ("spine", min(i, n - 2))

    def ancestors(v):
        result = [v]
        while v in parent:
            v = parent[v]
            result.append(v)
        return result

    def one(block):
        paths = [ancestors(leaf_nodes[x]) for x in block]
        common = set(paths[0]).intersection(*map(set, paths[1:]))
        # The closest common ancestor has the longest path to the root.
        root = max(common, key=lambda v: len(ancestors(v)))
        nodes = set()
        for path in paths:
            nodes.update(path[:path.index(root) + 1])
        return root, nodes

    data = [one(b) for b in blocks]
    if any(data[i][1] & data[j][1]
           for i in range(len(blocks)) for j in range(i)):
        return None
    arcs = {(i, j) for i in range(len(blocks)) for j in range(len(blocks))
            if i != j and data[i][0] in ancestors(data[j][0])}
    return arcs


def acyclic(vertices, arcs):
    remaining = set(range(vertices))
    while remaining:
        ready = {v for v in remaining
                 if not any((u, v) in arcs for u in remaining)}
        if not ready:
            return False
        remaining -= ready
    return True


def brute_aaf(p, q):
    # A fresh common top leaf stands for the standard root marker.
    rho = len(p)
    p, q = [rho] + list(p), [rho] + list(q)
    tp, tq = tree(p), tree(q)
    best = len(p)
    feasible = 0
    for blocks in partitions(p):
        if any(restrict(tp, b) != restrict(tq, b) for b in blocks):
            continue
        a, b = literal_forest_data(p, blocks), literal_forest_data(q, blocks)
        if a is None or b is None or not acyclic(len(blocks), a | b):
            continue
        feasible += 1
        best = min(best, len(blocks) - 1)
    return best, feasible


def lcs(a, b):
    row = [0] * (len(b) + 1)
    for x in a:
        prev = row[:]
        for j, y in enumerate(b, 1):
            row[j] = prev[j - 1] + 1 if x == y else max(prev[j], row[j - 1])
    return row[-1]


def lts(order, priority):
    rank = {x: i for i, x in enumerate(priority)}
    result = {x: [] for x in order}
    owner = order[-1]
    for x in order[-2::-1]:
        if rank[x] < rank[owner]:
            result[x].append(owner)
            owner = x
        else:
            result[owner].insert(0, x)
    return result


def brute_tc(p, q):
    best = 0
    for priority in itertools.permutations(p):
        a, b = lts(p, priority), lts(q, priority)
        best = max(best, sum(lcs(a[x], b[x]) for x in p))
    return len(p) - 1 - best


def run():
    counts = dict(literal_restrictions=0, literal_aaf_instances=0,
                  feasible_literal_forests=0, exhaustive_lts_instances=0,
                  large_instances=0)
    rng = random.Random(20261129)
    for n in range(1, 8):
        p = list(range(n))
        qs = list(itertools.permutations(p))
        if n >= 6:
            rng.shuffle(qs)
            qs = qs[:80]
        for q in qs:
            answer = module.solve(p, q)
            mast = brute_mast(p, q)
            assert answer["maximum_agreement_subtree_size"] == mast, (p, q, answer, mast)
            chosen = set(answer["agreement_subtree_order"])
            assert restrict(tree(p), chosen) == restrict(tree(q), chosen)
            counts["literal_restrictions"] += 1
            if n >= 2 and n <= 4:
                optimum, forests = brute_aaf(p, q)
                assert optimum == n - mast, (p, q, optimum, mast)
                counts["literal_aaf_instances"] += 1
                counts["feasible_literal_forests"] += forests
            if n <= 5 or (n == 6 and counts["exhaustive_lts_instances"] < 180):
                assert brute_tc(p, q) == n - mast, (p, q)
                counts["exhaustive_lts_instances"] += 1
    for n in [100, 1000, 10000]:
        p, q = list(range(n)), list(range(n))
        rng.shuffle(q)
        answer = module.solve(p, q)
        s = set(answer["agreement_subtree_order"])
        a, b = [x for x in p if x in s], [x for x in q if x in s]
        assert a[:-2] == b[:-2] and set(a[-2:]) == set(b[-2:])
        counts["large_instances"] += 1
    return counts


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
