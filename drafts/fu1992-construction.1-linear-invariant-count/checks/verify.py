#!/usr/bin/env python3
"""Exact independent checks. Does not invoke Lean, Lake, or a compiler."""
from __future__ import annotations

import itertools
import json
from functools import lru_cache
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
B = sp.Matrix([[1, 1, 1, 0], [1, 1, -1, 0],
               [1, -1, 0, 1], [1, -1, 0, -1]])
BI = B.inv()


def operator(p):
    return sp.Matrix([[1, p[0], 0, 0], [0, p[1], 0, 0],
                      [0, p[2], p[4], 0], [0, p[3], 0, p[5]]])


def source(M):
    return (all(sum(M[i, j] for j in range(4)) == 1 for i in range(4))
            and M[0, 2] == M[0, 3] and M[1, 2] == M[1, 3]
            and M[2, 0] == M[2, 1] and M[3, 0] == M[3, 1]
            and sp.expand(M[0, 1] + M[0, 2] - M[1, 0] - M[1, 2]) == 0
            and sp.expand(M[2, 0] + M[2, 3] - M[3, 0] - M[3, 2]) == 0)


def matrix_checks():
    a, b, d, e, f, g = sp.symbols("a b d e f g")
    c, h = a+b-d, e+f-g
    M = sp.Matrix([[1-a-2*b, a, b, b], [c, 1-c-2*d, d, d],
                   [e, e, 1-2*e-f, f], [g, g, h, 1-2*g-h]])
    T = sp.simplify(BI*M*B)
    p = [T[0, 1], T[1, 1], T[2, 1], T[3, 1], T[2, 2], T[3, 3]]
    assert sp.simplify(T-operator(p)) == sp.zeros(4)
    ps = sp.symbols("p0:6")
    assert source(sp.simplify(B*operator(ps)*BI))
    elementary = []
    for out, inp in [(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (2, 2), (3, 3)]:
        E = sp.zeros(4)
        E[out, inp] = 1
        elementary.append(E)
    frames = [elementary[0]] + [elementary[0]+E/4 for E in elementary[1:]]
    raw = [B*F*BI for F in frames]
    for M in raw:
        assert source(M)
        assert all(sp.Rational(1, 8) <= x <= sp.Rational(3, 8) for x in M)
    assert frames[0] == elementary[0]
    for j in range(1, 7):
        assert 4*frames[j]-4*frames[0] == elementary[j]
    assert sp.Matrix.hstack(*[M.reshape(16, 1) for M in raw]).rank() == 7
    stem = B*operator([0, sp.Rational(1, 2), 0, 0,
                      sp.Rational(1, 2), sp.Rational(1, 2)])*BI
    assert stem == (sp.eye(4)+sp.ones(4)/4)/2
    assert stem.det() != 0 and all(x > 0 for x in stem)
    return elementary, frames


SUPPORT = {"0": set(), "E": {0}, "R": {2}, "Y": {3}, "F": set(range(4))}


def merge(a, b):
    if a == "0" or b == "0":
        return "0"
    if a == "E":
        return b
    if b == "E":
        return a
    if {a, b} == {"R", "Y"}:
        return "0"
    return "F"


def merge_checks(elementary):
    for a, sa in SUPPORT.items():
        for b, sb in SUPPORT.items():
            reachable = set()
            for i, j, E in itertools.product(sa, sb, elementary):
                v = BI*sp.Matrix([B[k, i]*B[k, j] for k in range(4)])
                y = E*v
                reachable.update(k for k in range(4) if y[k] != 0)
            assert reachable == SUPPORT[merge(a, b)]


@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    result = set()
    for a in range(1, n//2+1):
        for l, r in itertools.product(shapes(a), shapes(n-a)):
            result.add(tuple(sorted((l, r), key=repr)))
    return tuple(sorted(result, key=repr))


def size(t):
    return 1 if t is None else size(t[0])+size(t[1])


def scalar(t):
    if t is None:
        return 1, 4, True
    a, x, cl = scalar(t[0])
    b, y, cr = scalar(t[1])
    return a+b, x*y-2*a*b, (a == 1 or b == 1) and cl and cr


def word_state(t, word, offset=0):
    if t is None:
        return ("E", "F", "R", "Y")[word[offset]], offset+1
    a, offset = word_state(t[0], word, offset)
    b, offset = word_state(t[1], word, offset)
    return merge(a, b), offset


def lca_witness(t, word, offset=0):
    """Nguyen–Speed criterion, independent of the five-state transition table.

    A witness is an R/Y pair with all other descendant labels below its LCA E.
    Each nontrivial rooted subtree has that LCA at its top precisely when its
    entire non-E multiset consists of one R and one Y, in different children.
    Taking the union over all subtrees also covers witnesses below the root.
    """
    if t is None:
        label = word[offset]
        return (() if label == 0 else (label,)), False, offset+1
    la, lw, offset = lca_witness(t[0], word, offset)
    ra, rw, offset = lca_witness(t[1], word, offset)
    active = la+ra
    here = (la == (2,) and ra == (3,)) or (la == (3,) and ra == (2,))
    return active, lw or rw or here, offset


def counting_checks():
    rows, tested = [], 0
    for n in range(1, 8):
        dimensions = []
        for t in shapes(n):
            counts = dict.fromkeys(SUPPORT, 0)
            for word in itertools.product(range(4), repeat=n):
                k, end = word_state(t, word)
                _, witness, end2 = lca_witness(t, word)
                assert end == end2 == n
                assert (k == "0") == witness
                counts[k] += 1
                tested += 1
            _, S, cat = scalar(t)
            assert counts["E"] == 1 and counts["R"] == counts["Y"] == n
            assert counts["0"] == 4**n-S
            assert counts["0"] >= (2*4**n-6*n-2)//9
            assert (counts["0"] == (2*4**n-6*n-2)//9) == cat
            dimensions.append(counts["0"])
        rows.append({"leaves": n, "rooted_unordered_shapes": len(shapes(n)),
                     "dimensions": sorted(dimensions), "minimum": min(dimensions),
                     "maximum": max(dimensions)})
    assert rows[3]["dimensions"] == [54, 68]
    assert rows[4]["dimensions"] == [224, 280, 308]
    assert rows[5]["minimum"] == 906
    a, b = sp.symbols("a b")
    A, C = sp.symbols("A C")
    # Substitute A=4^a and C=4^b; 4^(a+b)=AC.
    Uab, Ua, Ub = (7*A*C+6*(a+b)+2)/9, (7*A+6*a+2)/9, (7*C+6*b+2)/9
    assert sp.expand(Uab-Ua*Ub+2*a*b-sp.Rational(14, 81)*(A-3*a-1)*(C-3*b-1)) == 0
    return rows, tested


def product_coeff(x, y):
    return sp.Matrix([x[0]*y[0]+x[1]*y[1]+(x[2]*y[2]+x[3]*y[3])/2,
                      x[0]*y[1]+x[1]*y[0]+(x[2]*y[2]-x[3]*y[3])/2,
                      x[0]*y[2]+x[2]*y[0]+x[1]*y[2]+x[2]*y[1],
                      x[0]*y[3]+x[3]*y[0]-x[1]*y[3]-x[3]*y[1]])


def coordinate_checks(frames):
    """Direct raw nucleotide pruning vs observable recursion, all n<=4 shapes."""
    index = itertools.count()

    def build(t):
        j = next(index)
        T = (2*frames[j % 7]+3*frames[(j+1) % 7]+5*frames[(j+4) % 7])/10
        M = B*T*BI
        if t is None:
            return M, T, sp.eye(4), sp.eye(4)
        pl, ol, _, _ = build(t[0])
        pr, or_, _, _ = build(t[1])
        raw = sp.Matrix.hstack(*[sp.Matrix([pl[k, i]*pr[k, j] for k in range(4)])
                                for i in range(pl.cols) for j in range(pr.cols)])
        obs = sp.Matrix.hstack(*[product_coeff(ol[:, i], or_[:, j])
                                for i in range(ol.cols) for j in range(or_.cols)])
        return M*raw, T*obs, raw, obs

    tested = 0
    for n in range(1, 5):
        K, KI = B, BI
        for _ in range(1, n):
            K, KI = sp.kronecker_product(K, B), sp.kronecker_product(KI, BI)
        assert KI*K == sp.eye(4**n)
        for t in shapes(n):
            raw, obs, raw_root, obs_root = build(t)
            assert raw*K == B*obs
            assert raw_root*K == B*obs_root
            tested += 4**n
    return tested


def main():
    elementary, frames = matrix_checks()
    merge_checks(elementary)
    rows, words = counting_checks()
    coordinates = coordinate_checks(frames)
    result = {"status": "passed", "verification": "exact SymPy/rational and finite checks; no Lean compilation",
              "literal_source_parameterization": True, "positive_interpolation_matrices": 7,
              "finite_support_merge_cases": 25, "nguyen_speed_word_shape_cases": words,
              "raw_nucleotide_coordinate_columns": coordinates,
              "rooted_shape_counts": rows, "extremal_factorization": True}
    (ROOT/"checks/results.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
