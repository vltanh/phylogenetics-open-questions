#!/usr/bin/env python3
"""Independent finite checks using literal marked trees and literal arc edits.

Check graph realizations, prices, optima and separate modification budgets.
"""

from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import argparse
import subprocess
import random

from solver import arc_cost, feedback, graph, ordered_graph, round_cotree, solve


@lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    result = []
    first, rest = labels[0], labels[1:]
    for k in range(len(rest)):
        for extra in combinations(rest, k):
            left = (first,) + extra
            right = tuple(v for v in rest if v not in extra)
            for l in trees(left):
                for r in trees(right):
                    result.append((l, r))
    return tuple(result)


def marks(t):
    if isinstance(t, int):
        return (t,)
    return tuple((ml, l, mr, r) for l in marks(t[0]) for r in marks(t[1])
                 for ml, mr in product((False, True), repeat=2))


def marked_leaves(t):
    return (t,) if isinstance(t, int) else marked_leaves(t[1]) + marked_leaves(t[3])


def active(t, y):
    if isinstance(t, int):
        assert t == y
        return False
    ml, l, mr, r = t
    return (ml or active(l, y)) if y in marked_leaves(l) else (mr or active(r, y))


def xenology(t, x, y):
    """Evaluate the path from lca(x,y) to y in an actual edge-marked tree."""
    if isinstance(t, int):
        assert x == y == t
        return False
    ml, l, mr, r = t
    xl, yl = x in marked_leaves(l), y in marked_leaves(l)
    if xl and yl:
        return xenology(l, x, y)
    if not xl and not yl:
        return xenology(r, x, y)
    return (ml or active(l, y)) if yl else (mr or active(r, y))


def mask_of_graph(edges, n):
    return sum(1 << (n * x + y) for x, y in edges)


def tournament(n, mask):
    t = [[0] * n for _ in range(n)]
    for k, (x, y) in enumerate(combinations(range(n), 2)):
        t[x][y] = (mask >> k) & 1
        t[y][x] = 1 - t[x][y]
    return t


def cotrees(t):
    if isinstance(t, int):
        return (t,)
    return tuple((op, l, r) for l in cotrees(t[0]) for r in cotrees(t[1])
                 for op in ("parallel", "series", "forward", "backward"))


def all_parallel(c):
    return isinstance(c, int) or (c[0] == "parallel" and all_parallel(c[1])
                                 and all_parallel(c[2]))


def no_series(c):
    return isinstance(c, int) or (c[0] != "series" and no_series(c[1]) and no_series(c[2]))


def fitch_form(c):
    if isinstance(c, int):
        return True
    mode, l, r = c
    if mode == "parallel":
        return all_parallel(l) and all_parallel(r)
    if mode == "series":
        return fitch_form(l) and fitch_form(r)
    if mode == "forward":
        return fitch_form(l) and fitch_form(r) and no_series(l)
    return fitch_form(l) and fitch_form(r) and no_series(r)


def check():
    for n in range(1, 6):
        labelled = tuple(range(n))
        fitch = set()
        for t in trees(labelled):
            for m in marks(t):
                fitch.add(sum(1 << (n*x+y) for x in labelled for y in labelled
                              if xenology(m, x, y)))
        form_graphs = {mask_of_graph(graph(c), n) for t in trees(labelled)
                       for c in cotrees(t) if fitch_form(c)}
        assert form_graphs == fitch, (n, len(form_graphs), len(fitch))
        ranking_masks = tuple(mask_of_graph(ordered_graph(p), n) for p in permutations(labelled))
        assert all(m in fitch for m in ranking_masks)
        for m in range(1 << (n * (n-1) // 2)):
            t = tournament(n, m)
            tm = sum(1 << (n*x+y) for x in labelled for y in labelled if t[x][y])
            actual_edit = min((tm ^ fm).bit_count() for fm in fitch)
            twice_fast = min((tm ^ om).bit_count() for om in ranking_masks)
            assert actual_edit == twice_fast and actual_edit % 2 == 0
            pareto = [((tm & ~fm).bit_count(), (fm & ~tm).bit_count()) for fm in fitch]
            best = min((tm & ~om).bit_count() for om in ranking_masks)
            assert 2*best == twice_fast
            assert (best, best) in pareto
            assert min(max(a, b) for a, b in pareto) == best
            assert all(a+b >= 2*best for a, b in pareto)
    # Compare every cotree and tournament through four vertices.
    for n in range(1, 5):
        w = [[int(x != y) for y in range(n)] for x in range(n)]
        for shape in trees(tuple(range(n))):
            for c in cotrees(shape):
                cg = graph(c)
                for mask in range(1 << (n * (n-1) // 2)):
                    t = tournament(n, mask)
                    order = round_cotree(t, w, c)
                    assert sorted(order) == list(range(n))
                    after = arc_cost(t, w, ordered_graph(order))
                    assert after == 2 * feedback(t, w, order)
                    assert after <= arc_cost(t, w, cg)
    rng = random.Random(20261129)
    for _ in range(250):
        n = rng.randrange(2, 9)
        def random_tree(v):
            if len(v) == 1:
                return v[0]
            k = rng.randrange(1, len(v))
            return (rng.choice(("parallel", "series", "forward", "backward")),
                    random_tree(v[:k]), random_tree(v[k:]))
        labels = list(range(n))
        rng.shuffle(labels)
        c = random_tree(labels)
        t = tournament(n, rng.randrange(1 << (n * (n-1) // 2)))
        w = [[0] * n for _ in range(n)]
        for x, y in combinations(range(n), 2):
            w[x][y] = w[y][x] = rng.randrange(8)
        solve({"tournament": t, "weights": w, "cotree": c})
    # A directed path can be acyclic and need an edit.
    path = {(0, 1), (1, 2)}
    path_mask = mask_of_graph(path, 3)
    fitch_three = {sum(1 << (3*x+y) for x in range(3) for y in range(3)
                       if xenology(m, x, y))
                   for t in trees((0, 1, 2)) for m in marks(t)}
    assert min((path_mask ^ f).bit_count() for f in fitch_three) == 1
    # A directed cycle has an optimal target with a bidirected pair.
    t = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    c = ("series", 0, ("forward", 1, 2))
    example = solve({"tournament": t, "cotree": c})
    assert example["cotree_edit_cost"] == example["order_edit_cost"] == 2
    for bad in [
        {"tournament": t, "cotree": c, "weights": []},
        {"tournament": t, "cotree": ("series", 0, 0)},
        {"tournament": t, "cotree": ("series", False, ("forward", 1, 2))},
        {"tournament": t, "cotree": c, "weights": [[0, 0, 0], [1, 0, 0], [0, 0, 0]]},
        {"tournament": [[1]], "cotree": 0},
    ]:
        try:
            solve(bad)
        except ValueError:
            continue
        raise AssertionError(bad)


def check_lean():
    t = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    c = ("series", 0, ("forward", 1, 2))
    expected = []
    for w in [[[1]*3 for _ in t], [[i+j for j in range(3)] for i in range(3)]]:
        data = solve({"tournament": t, "weights": w, "cotree": c})
        expected.append([data[x] for x in ("cotree_edit_cost", "order_edit_cost", "feedback_weight")])
        for p in [(0, 1, 2), (1, 0, 2)]:
            target = ordered_graph(p)
            deleted = sum(w[i][j] for i in p for j in p if t[i][j] and (i, j) not in target)
            added = sum(w[i][j] for i, j in target if not t[i][j])
            expected.append([arc_cost(t, w, target), deleted, added, feedback(t, w, p)])
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "scripts/RunOrders.lean"]
    lines = subprocess.check_output(cmd, text=True, cwd=Path(__file__).resolve().parents[1]/"lean")
    assert [list(map(int, row.split())) for row in lines.splitlines()] == expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    check()
    print("PASS marked binary trees, cotrees, total and separate budgets and weighted rounding")
    if args.lean:
        check_lean()
        print("PASS Lean order prices and rounded costs")
