#!/usr/bin/env python3
"""Independent exact enumeration of actual columns and ordered ancestral histories.

Only standard-library integer/Fraction arithmetic. Does not invoke Lean.
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
from math import comb, prod
from pathlib import Path
import random

ROOT = Path(__file__).resolve().parents[1]


def word_weight(weights, word):
    return prod((weights[a] for a in word), start=Q(1))


def erase(word):
    return tuple(a for a in word if a is not None)


def inflate(visible, runs):
    assert len(runs) == len(visible) + 1
    result = []
    for a, n in zip(visible, runs):
        result.extend([None] * n)
        result.append(a)
    result.extend([None] * runs[-1])
    return tuple(result)


def split_runs(word):
    visible, runs = [], [0]
    for a in word:
        if a is None:
            runs[-1] += 1
        else:
            visible.append(a)
            runs.append(0)
    return tuple(visible), tuple(runs)


def check_erasure():
    hist_count = fibre_count = 0
    for v in ((Q(1, 5),), (Q(1, 7), Q(2, 7)), (Q(1, 8),) * 3):
        g = Q(1, 8)
        weights = {None: g, **dict(enumerate(v))}
        C = 1 - sum(weights.values())
        assert C > 0
        N = 7 if len(v) == 3 else 6
        buckets = defaultdict(Q)
        for n in range(N + 1):
            for history in product(weights, repeat=n):
                vis, runs = split_runs(history)
                assert inflate(vis, runs) == history
                assert erase(history) == vis
                buckets[vis] += C * word_weight(weights, history)
                hist_count += 1
        for vis, mass in buckets.items():
            L = len(vis)
            exact_truncation = C * word_weight(dict(enumerate(v)), vis) * sum(
                (comb(k + L, L) * g**k for k in range(N - L + 1)), start=Q(0))
            assert mass == exact_truncation
            fibre_count += 1
        # Rectangular truncation of the actual independent gap runs factors exactly.
        for L in range(5):
            vis = (0,) * L
            histories = [inflate(vis, r) for r in product(range(4), repeat=L + 1)]
            assert len(histories) == len(set(histories))
            assert all(erase(h) == vis for h in histories)
            direct = sum((C * word_weight(weights, h) for h in histories), start=Q(0))
            factorized = C * v[0]**L * sum((g**k for k in range(4)), start=Q(0))**(L + 1)
            assert direct == factorized
    return {"ordered_histories": hist_count, "erasure_fibres": fibre_count}


def check_deletion():
    p, d1, d2 = Q(1, 2), Q(1, 2), Q(1, 2)
    # Actual independent leaf-deletion coins, then the observed homology column.
    site = {}
    for left, right in product((False, True), repeat=2):
        u = None if not left and not right else (left, right)
        site[u] = (1 - d1 if left else d1) * (1 - d2 if right else d2)
    assert sum(site.values()) == 1
    weights = {u: p * z for u, z in site.items()}
    target = ((True, True),)
    C, g, r = 1 - p, weights[None], weights[target[0]]
    exact = C * r / (1 - g)**2
    published = C * r / (1 - g)
    assert exact == Q(4, 49) and published == Q(1, 14)
    assert exact - published == Q(1, 98)
    short = []
    for n in range(1, 4):
        for history in product(site, repeat=n):
            if erase(history) == target:
                # Independently form geometric root mass times independent site probabilities.
                mass = (1 - p) * p**n * word_weight(site, history)
                short.append((history, mass))
    assert len(short) == 6
    finite = sum((m for _, m in short), start=Q(0))
    assert finite == Q(83, 1024) > published
    S = sum(weights.values()) - g
    published_total = C / ((1 - g) * (1 - S))
    assert published_total == Q(32, 35)
    return {"true_single_homology": str(exact), "published_single_factor": str(published),
            "finite_witness_histories": len(short), "finite_witness_mass": str(finite),
            "published_ordered_total": str(published_total)}


def check_letter_marginal():
    cases = words = 0
    for q in (2, 4):
        for d1, d2 in ((Q(1, 2), Q(1, 2)), (Q(1, 4), Q(2, 3))):
            pi = [Q(i + 1, q * (q + 1) // 2) for i in range(q)]
            P1 = [[Q(1, q) for _ in range(q)] for _ in range(q)]
            P2 = [[pi[(j-i) % q] for j in range(q)] for i in range(q)]
            labelled, masks = {}, defaultdict(Q)
            for u, v in product(range(-1, q), repeat=2):
                labelled[u, v] = sum((pi[i] * (d1 if u < 0 else (1-d1)*P1[i][u]) *
                    (d2 if v < 0 else (1-d2)*P2[i][v]) for i in range(q)), Q(0))
                masks[u >= 0, v >= 0] += labelled[u, v]
            assert sum(labelled.values()) == 1
            for b, c in product((False, True), repeat=2):
                assert masks[b, c] == (1-d1 if b else d1)*(1-d2 if c else d2)
            for n in range(4):
                pushed = defaultdict(Q)
                for x in product(labelled, repeat=n):
                    y = tuple((u >= 0, v >= 0) for u, v in x)
                    pushed[y] += word_weight(labelled, x)
                    words += 1
                for y, mass in pushed.items():
                    assert mass == word_weight(masks, y)
                    assert Q(1, 2)**(n+1)*mass == Q(1, 2)*word_weight(
                        {a: Q(1, 2)*w for a, w in masks.items()}, y)
            cases += 1
    return {"arbitrary_letter_models": cases, "labelled_history_words": words}


@lru_cache(None)
def shapes(leaves):
    if leaves == 1:
        return (None,)
    return tuple((l, r) for n in range(1, leaves)
                 for l in shapes(n) for r in shapes(leaves - n))


def edges(shape, prefix=()):
    if shape is None:
        return []
    return [prefix + (0,), prefix + (1,)] + edges(shape[0], prefix + (0,)) + edges(shape[1], prefix + (1,))


def scalar_masses(shape, xi, prefix=()):
    if shape is None:
        return Q(1), Q(0), Q(0)
    dl, fl, al = scalar_masses(shape[0], xi, prefix + (0,))
    dr, fr, ar = scalar_masses(shape[1], xi, prefix + (1,))
    x, y = xi[prefix + (0,)], xi[prefix + (1,)]
    a, b = (1-x)*dl, (1-y)*dr
    return a*b, x*dl+fl+y*dr+fr, al+ar+(1-a)*(1-b)


def on_one_lineage(xi):
    active = [e for e, x in xi.items() if x > 0]
    return all(a[:len(b)] == b or b[:len(a)] == a for a, b in product(active, repeat=2))


def check_branching():
    count = 0
    for n in range(1, 6):
        grid = (Q(0), Q(1, 4), Q(1, 2)) if n <= 4 else (Q(0), Q(1, 3))
        for shape in shapes(n):
            es = edges(shape)
            for values in product(grid, repeat=len(es)):
                xi = dict(zip(es, values))
                D, F, defect = scalar_masses(shape, xi)
                assert 0 < D <= 1 and F >= 0 and defect >= 0
                assert D + F - 1 == defect
                assert (defect == 0) == on_one_lineage(xi)
                for p in (Q(0), Q(1, 2), Q(9, 10)):
                    C, S = (1-p)*D, p*D+F
                    if S < 1:
                        assert C/(1-S) == 1+defect/(1-S)
                        assert (C/(1-S) == 1) == on_one_lineage(xi)
                    else:
                        assert defect > 0
                count += 1
    return {"all_tree_parameter_cases": count}


def column_recursion(shape, xi, transitions, inserted, q, prefix=()):
    if shape is None:
        columns = tuple((a,) for a in range(-1, q))
        inherited = [{u: Q(int(u[0] == i)) for u in columns} for i in range(q)]
        return columns, inherited, {u: Q(0) for u in columns}, (-1,)
    lc, lr, lb, lg = column_recursion(shape[0], xi, transitions, inserted, q, prefix + (0,))
    rc, rr, rb, rg = column_recursion(shape[1], xi, transitions, inserted, q, prefix + (1,))
    el, er = prefix + (0,), prefix + (1,)
    columns = tuple(u+v for u in lc for v in rc)
    inherited = [dict() for _ in range(q)]
    born = {}
    for u in lc:
        for v in rc:
            for i in range(q):
                inherited[i][u+v] = ((1-xi[el])*sum((transitions[el][i][j]*lr[j][u] for j in range(q)), Q(0)) *
                                     (1-xi[er])*sum((transitions[er][i][j]*rr[j][v] for j in range(q)), Q(0)))
            left = xi[el]*sum((inserted[el][j]*lr[j][u] for j in range(q)), Q(0)) + lb[u]
            right = xi[er]*sum((inserted[er][j]*rr[j][v] for j in range(q)), Q(0)) + rb[v]
            born[u+v] = left*int(v == rg)+int(u == lg)*right
    return columns, inherited, born, lg+rg


def check_actual_columns():
    rng = random.Random(20080919)
    cases = observations = 0
    for q in (1, 2):
        for n in range(1, 6):
            for shape in shapes(n):
                for _ in range(4):
                    es = edges(shape)
                    xi = {e: rng.choice((Q(0), Q(1, 4), Q(1, 2))) for e in es}
                    transitions, inserted = {}, {}
                    for e in es:
                        if q == 1:
                            transitions[e], inserted[e] = [[Q(1)]], [Q(1)]
                        else:
                            rows = [rng.choice((Q(1, 3), Q(2, 5), Q(3, 4))) for _ in range(2)]
                            transitions[e] = [[a, 1-a] for a in rows]
                            a = rng.choice((Q(1, 4), Q(2, 3)))
                            inserted[e] = [a, 1-a]
                    columns, inherited, born, gap = column_recursion(shape, xi, transitions, inserted, q)
                    D, F, defect = scalar_masses(shape, xi)
                    for row in inherited:
                        assert sum(row.values()) == D and row[gap] == 0
                        assert all(x >= 0 for x in row.values())
                    assert sum(born.values()) == F and born[gap] == 0
                    pi = [Q(1)] if q == 1 else [Q(1, 3), Q(2, 3)]
                    p = Q(1, 2)
                    w = {u: p*sum((pi[i]*inherited[i][u] for i in range(q)), Q(0)) + born[u] for u in columns}
                    assert sum(w.values()) == p*D+F
                    if n <= 2:
                        for L in range(4):
                            direct = sum((word_weight(w, x) for x in product(columns, repeat=L)), Q(0))
                            assert direct == sum(w.values())**L
                    observations += len(columns)
                    cases += 1
    D, F, _ = scalar_masses((None, None), {(0,): Q(1,4), (1,): Q(1,4)})
    assert Q(1,2)*D/(1-Q(1,2)*D-F) == Q(9,7)
    return {"actual_tree_models": cases, "actual_column_patterns": observations}


def main():
    report = {"arithmetic": "exact Python Fraction", "status": "PASS", "lean_compiled": False,
              "erasure": check_erasure(), "deletion": check_deletion(),
              "letter_marginal": check_letter_marginal(),
              "branching": check_branching(), "columns": check_actual_columns()}
    (ROOT / "checks/results.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
