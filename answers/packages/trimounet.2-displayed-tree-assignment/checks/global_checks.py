"""Exact whole-locus assignments on synthetic finite-state models."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from global_assignment import (
    Model, assign, embeddings, likelihood, orientations, simplex_rows, usage,
)


ARCS = ((0, 1), (0, 3), (1, 2), (1, 5), (2, 6), (3, 4), (3, 7), (4, 8))
LABELS = dict(zip("ABCD", range(5, 9)))
HORIZ = ((2, 4),)
SHARED = (("A", "B"), ("C", "D"))
FORWARD = ("C", ("A", ("B", "D")))
REVERSE = ("A", ("C", ("B", "D")))
UNIFORM = (F(1, 2), F(1, 2))
KERNEL = ((F(3, 4), F(1, 4)), (F(1, 4), F(3, 4)))
FIXED = Model((UNIFORM,), (KERNEL,))


def parent_map(tree):
    parents = {tree: None}
    if isinstance(tree, tuple):
        for child in tree:
            parents.update(parent_map(child))
            parents[child] = tree
    return parents


def direct(tree, site, pi, kernels):
    """Sum explicitly over all complete assignments of states."""
    ps = parent_map(tree)
    hidden = [x for x in ps if x not in site]
    total = F(0)
    for y in product(range(len(pi)), repeat=len(hidden)):
        states = dict(zip(hidden, y))
        states.update(site)
        total += pi[states[tree]] * prod(kernels[v][states[u]][states[v]]
                                        for v, u in ps.items() if u is not None)
    return total


def check_law(tree, pi=UNIFORM, M=KERNEL):
    ps = parent_map(tree)
    tips = [x for x in ps if isinstance(x, str)]
    matrices = {v: M for v in ps if v != tree}
    for n in range(len(tips) + 1):
        for labels in combinations(tips, n):
            total = 0
            for xs in product(range(len(pi)), repeat=n):
                data = dict(zip(labels, xs))
                p = direct(tree, data, pi, matrices)
                assert p == likelihood(tree, [data], pi, matrices)
                total += p
            assert total == 1


def check_grid():
    for k in (2, 3, 4):
        for m in range(k + 1, k + 6):
            rows = list(simplex_rows(k, m))
            for counts in product(range(6), repeat=k):
                if sum(counts) != 5:
                    continue
                p = tuple(F(x, 5) for x in counts)
                rounded = [int((m - k) * x) + 1 for x in p]
                rounded[0] += m - sum(rounded)
                q = tuple(F(x, m) for x in rounded)
                assert q in rows and all(y >= F(m - k, m) * x for x, y in zip(p, q))
    tree = ("A", ("B", "C"))
    columns = [{"A": 1, "B": 0, "C": 0}, {"A": 0, "B": 1}, {"C": 0}]
    model = Model.grid(2, 3)
    result = model.profile(tree, columns)
    edges = [x for x in parent_map(tree) if x != tree]
    scores = []
    for pi in model.roots:
        for Ms in product(model.matrices, repeat=len(edges)):
            kernels = dict(zip(edges, Ms))
            scores.append(prod(direct(tree, x, pi, kernels) for x in columns))
    assert max(scores) == result.value and len(scores) == result.size
    assert result.rho == F(1, 3) ** 15
    point = ((1, 0), (0, 1))
    kernels = dict(zip(edges, (point, KERNEL, point, KERNEL)))
    outside = prod(direct(tree, x, (F(1, 6), F(5, 6)), kernels) for x in columns)
    assert 0 < outside * result.rho <= result.value
    other = model.profile(("B", ("A", "C")), columns)
    lo, hi = result.interval_ratio(other)
    assert lo == result.value * other.rho / other.value
    assert hi == result.value / (result.rho * other.value)


def check_merged_orientations():
    ds = embeddings(ARCS, HORIZ, LABELS)
    assert set(ds) == {(0,), (1,)}
    assert {h.tree for h in ds[(0,)]} == {FORWARD, SHARED}
    assert {h.tree for h in ds[(1,)]} == {REVERSE, SHARED}
    assert embeddings(ARCS + HORIZ, (), LABELS)[()] == ds[(0,)]
    partial = orientations(ARCS[:-1], ((4, 8), *HORIZ), LABELS)
    assert set(partial) == {(0, 0), (0, 1)}
    for bad in [ARCS + ((1, 0),), ARCS + ((2, 3),), ARCS[:-1]]:
        try:
            orientations(bad, HORIZ, LABELS)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid representation accepted")
    for t in [FORWARD, REVERSE, SHARED]:
        check_law(t)
    check_law(("C", ("A", "B")), (F(1, 3), F(2, 3)), (UNIFORM, KERNEL[1]))

    weights = {
        SHARED: (58, 30, 30, 42, 30, 18, 18, 30),
        FORWARD: (57, 27, 39, 21, 27, 33, 21, 31),
        REVERSE: (57, 27, 31, 21, 27, 33, 21, 39),
    }
    for p, q in product(weights.values(), repeat=2):
        if p != q:
            assert prod(F(x, y) ** (16 * x) for x, y in zip(p, q)) > 120

    def typical(tree):
        kernels = {v: KERNEL for v in parent_map(tree) if v != tree}
        result = []
        for v in product(range(2), repeat=len(LABELS)):
            site = dict(zip(LABELS, v))
            n = direct(tree, site, UNIFORM, kernels) * 4096
            key = tuple(x ^ v[0] for x in v)
            j = 4 * key[1] + 2 * key[2] + key[3]
            assert n == 8 * weights[tree][j]
            result.extend([site] * int(n))
        assert len(result) == 4096
        return result

    a, b, t = map(typical, (FORWARD, REVERSE, SHARED))
    level = F(1, 20)
    horizontal = lambda d, h: h.uses(HORIZ[0]) or h.uses(HORIZ[0][::-1])
    for data, direction, topology in [([a, t], (0,), FORWARD), ([b, t], (1,), REVERSE)]:
        table = assign(ds, data, FIXED)
        _, best = table.optimize()
        confidence = table.confidence(level)
        assert confidence == best
        assert set(best) == {direction}
        assert [[h.tree for h in choices] for choices in best[direction]] == [[topology], [SHARED]]
        assert usage(confidence, horizontal) == (False, False)
        ratio = table.unconstrained(0).interval_ratio(FIXED.profile(SHARED, data[0]))
        assert ratio[0] == ratio[1] > 1
    blank = assign(ds, [[{}]], FIXED)
    assert blank.optimize() == (F(1), {d: (group,) for d, group in ds.items()})
    assert usage(blank.confidence(level), horizontal) == (True, True)
    common = assign(ds, [t], FIXED)
    assert usage(common.confidence(level), horizontal) == (True, False)
    assert set(common.optimize()[1]) == set(ds)
    conflict = assign(ds, [a, b], FIXED)
    score, best = conflict.optimize()
    assert set(best) == set(ds) and not conflict.confidence(level)
    assert score < prod(conflict.unconstrained(i).value for i in range(2))
    assert assign(ds, [], FIXED).optimize() == (F(1), {d: () for d in ds})

    triangle = embeddings(((0, 1), (0, 2), (1, 3), (2, 4)), ((1, 2),), {"x": 3, "y": 4})
    assert all(len(group) == 2 and all(h.tree == ("x", "y") for h in group)
               for group in triangle.values())
    assert assign(triangle, [[{"x": 0, "y": 1}]], FIXED).optimize()[1] == {
        d: (group,) for d, group in triangle.items()}


def check_fit_size():
    ds = embeddings(ARCS, HORIZ, LABELS)
    states = [dict(zip(LABELS, v)) for v in product(range(2), repeat=len(LABELS))]
    totals = {t: F(0) for t in (SHARED, FORWARD, REVERSE)}
    errors = totals.copy()
    alpha = F(1, 4)
    exact = Model((UNIFORM,), (((F(63, 64), F(1, 64)), (F(1, 64), F(63, 64))),))
    for x, y in product(states, repeat=2):
        table = assign(ds, [[x, y]], exact)
        allowed = {h.tree for hits in table.confidence(alpha).values() for h in hits[0]}
        for t, f in table.scores[0].items():
            totals[t] += f.value
            if t not in allowed:
                errors[t] += f.value
    assert all(v == 1 for v in totals.values())
    assert 0 < max(errors.values()) <= alpha


def run():
    check_grid()
    check_merged_orientations()
    check_fit_size()


if __name__ == "__main__":
    run()
    print("Whole-alignment assignment, grid, orientation and fit checks passed.")
