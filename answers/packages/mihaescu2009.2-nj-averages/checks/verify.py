"""Exact arithmetic checks of the sharp examples and aggregate bounds."""

from fractions import Fraction as F
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from row_budget import (  # noqa: E402
    caterpillar, four_clades, nj_results, perturb, positive_certificate,
    quartet_costs, tree_distances, tree_splits,
)


def metric(matrix):
    n = len(matrix)
    return all(matrix[i][j]+matrix[j][k] >= matrix[i][k]
               for i in range(n) for j in range(n) for k in range(n))


def all_agree(matrix, edges, recenter):
    n = len(matrix)
    good = tree_splits(edges,n)
    return all(run.splits == good for run in nj_results(matrix,all_ties=True,recenter=recenter))


def sharp_pair():
    for h in [F(39,10),F(4),F(41,10),F(20)]:
        edges = caterpillar(((0,1),(2,),(3,4)), h+1, (1,1))
        m = tree_distances(edges,5)
        out = perturb(m,[(0,2,h)])
        assert metric(out)
        runs = list(nj_results(out,all_ties=True))
        assert all(frozenset(run.joins[0]) == {1,2} for run in runs)
        correct = tree_splits(edges,5)
        if h < 4:
            assert all(run.splits == correct for run in runs)
        elif h == 4:
            assert any(run.splits == correct for run in runs)
            assert any(run.splits != correct for run in runs)
        else:
            assert all(run.splits != correct for run in runs)
    print("PASS: sharp one-outlier height 4, metric input and all ties")


def sharp_row():
    for h in [F(19,10),F(2),F(21,10),F(6)]:
        arm = h+1
        edges = caterpillar(((0,1),(2,),(3,),(4,5)),h+1,(arm,1,arm))
        m = tree_distances(edges,6)
        out = perturb(m,[(0,2,h),(3,4,h)])
        assert metric(out)
        runs = list(nj_results(out,all_ties=True))
        correct = tree_splits(edges,6)
        assert all({frozenset(x) for x in run.joins[:2]} ==
                   {frozenset((1,2)),frozenset((16,32))} for run in runs)
        if h < 2:
            assert positive_certificate(out,edges) == (1,h)
            assert all(run.splits == correct for run in runs)
        elif h == 2:
            assert any(run.splits == correct for run in runs)
            assert any(run.splits != correct for run in runs)
        else:
            assert all(run.splits != correct for run in runs)
    print("PASS: sharp positive row sum 2, metric input and all ties")


def signed_radius():
    edges = caterpillar(((0, 1), (2, 3)), 4, (1,))
    other_edges = caterpillar(((0, 2), (1, 3)), 4, (1,))
    truth = tree_distances(edges, 4)
    other = tree_distances(other_edges, 4)
    midpoint = [[(a + b) / 2 for a, b in zip(row, other_row)]
                for row, other_row in zip(truth, other)]
    assert metric(midpoint)
    for matrix in [truth, other]:
        assert max(sum(abs(a - b) for a, b in zip(row, other_row))
                   for row, other_row in zip(midpoint, matrix)) == 1
    recovered = {run.splits for run in nj_results(midpoint, all_ties=True)}
    assert recovered == {tree_splits(edges, 4), tree_splits(other_edges, 4)}
    for h in [F(9, 10), F(1), F(11, 10)]:
        out = perturb(truth, [(0, 1, h), (2, 3, h)])
        assert metric(out)
        correct = tree_splits(edges, 4)
        recovered = {run.splits for run in nj_results(out, all_ties=True)}
        assert (correct in recovered) == (h <= 1)
        assert (recovered == {correct}) == (h < 1)
    print("PASS: signed row radius 1 and an exact indistinguishable metric midpoint")


def many_wrong():
    for t in [2,3,8,12]:
        edges = four_clades(t)
        n = 4*t
        ideal = tree_distances(edges,n)
        errors = [(i,i+t,F(3,2)) for i in range(t)]
        errors += [(i+2*t,i+3*t,F(3,2)) for i in range(t)]
        out = perturb(ideal,errors)
        assert positive_certificate(out,edges) == (1,F(3,2))
        for i in range(t):
            for j in range(t):
                requested, *others = quartet_costs(out,i,i+t,j+2*t,j+3*t)
                assert requested > min(others)
        first = next(iter(nj_results(out)))
        second = next(iter(nj_results(out,recenter=True)))
        assert first == second
        assert first.splits == tree_splits(edges,n)
    print("PASS: quadratic family of wrong quartets, NJ recovers through 48 taxa")


def random_checks():
    rng = random.Random(939)
    shape = caterpillar(((0,1),(2,),(3,),(4,),(5,6)),3,(1,2,1,2))
    n = 7
    ideals = tree_distances(shape,n)
    for _ in range(40):
        errors = []
        remaining = [F(19,10)] * n
        pairs = [(i,j) for i in range(n) for j in range(i+1,n) if (i,j) not in [(0,1),(5,6)]]
        rng.shuffle(pairs)
        for i,j in pairs:
            e = rng.randrange(5)*min(remaining[i],remaining[j])/4
            if e:
                remaining[i] -= e
                remaining[j] -= e
                errors.append((i,j,e))
        out = perturb(ideals,errors)
        assert positive_certificate(out,shape)
        assert all_agree(out,shape,recenter=True)
    print("PASS: 40 seeded positive row-budget exact tie tests")


if __name__ == "__main__":
    sharp_pair()
    sharp_row()
    signed_radius()
    many_wrong()
    random_checks()
