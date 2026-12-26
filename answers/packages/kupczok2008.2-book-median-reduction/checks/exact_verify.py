#!/usr/bin/env python3
"""Independent exact algebraic checks for the paper's weighted certificates.

Uses exact SymPy integers/rationals/radicals. No optimizer or floating comparison
is used to accept a certificate. A symbolic inequality that cannot be decided
is rejected, never rounded.
"""
import json
from copy import deepcopy
from pathlib import Path
import sympy as s


def simp(x):
    return s.simplify(x)


def nonneg(x):
    result = simp(x).is_nonnegative
    if result is not True:
        raise AssertionError(f"nonnegativity not established exactly: {x}")


def positive(x):
    if simp(x).is_positive is not True:
        raise AssertionError(f"positivity not established exactly: {x}")


def zero(x):
    if simp(x) != 0:
        raise AssertionError(f"nonzero exact residual: {x}")


def vec(x):
    return s.Matrix(x)


def norm(x):
    return s.sqrt(simp(x.dot(x)))


def data(rows, labels=None):
    # rows: weight, page, spine vector, normal vector
    return [(s.sympify(w), p, vec(x), vec(y)) for w, p, x, y in rows], labels or sorted({r[1] for r in rows})


def stats(D, labels, x0):
    d, m = len(x0), len(D[0][3])
    g, a, A = s.zeros(d, 1), s.S.Zero, s.S.Zero
    P, Aj = {j: s.zeros(m, 1) for j in labels}, dict.fromkeys(labels, s.S.Zero)
    for w, j, x, y in D:
        nonneg(w)
        r = norm((x0-x).col_join(y))
        if r == 0:
            a += w
        else:
            q = w / r
            g += q * (x0-x)
            P[j] += q * y
            Aj[j] += q * norm(y)
            A += q * norm(y)
    return g, simp(a), {j: simp(A-Aj[j]-norm(P[j])) for j in labels}


def exact_loss(D, j, x, y):
    result = 0
    for w, k, xi, yi in D:
        n = y-yi if k == j else vec([norm(y)+norm(yi)])
        result += w * norm((x-xi).col_join(n))
    return simp(result)


def check_spine(D, labels, x0, expected_failed):
    g, a, b = stats(D, labels, x0)
    nonneg(a*a-g.dot(g))
    failed = []
    for j in labels:
        if b[j].is_nonnegative is True:
            continue
        if b[j].is_negative is not True:
            raise AssertionError("symbolic sign of the radial coefficient is undecided")
        defect = simp(g.dot(g)+b[j]**2-a*a)
        if defect.is_positive is True:
            failed.append(j)
        else:
            nonneg(-defect)
    assert failed == expected_failed
    return g, a, b


def check_dual(D, j, x, y, alpha, beta, gamma, expected):
    alpha, beta, gamma = list(map(vec, alpha)), list(map(vec, beta)), list(map(s.sympify, gamma))
    d, m = len(x), len(y)
    asum, bsum, c, value = s.zeros(d,1), s.zeros(m,1), s.S.Zero, s.S.Zero
    for i, (w,k,xi,yi) in enumerate(D):
        nonneg(w)
        tail = beta[i] if k == j else vec([gamma[i]])
        nonneg(w*w-alpha[i].dot(alpha[i])-tail.dot(tail))
        asum += alpha[i]
        value -= alpha[i].dot(xi)
        if k == j:
            bsum += beta[i]
            value -= beta[i].dot(yi)
        else:
            c += gamma[i]
            value += gamma[i]*norm(yi)
    for z in asum:
        zero(z)
    nonneg(c)
    nonneg(c*c-bsum.dot(bsum))
    zero(exact_loss(D,j,x,y)-value)
    zero(value-s.sympify(expected))
    return simp(value)


def run():
    reports = []
    D, labels = data([
        (1,0,[2],[4,0]), (1,0,[8],[4,0]), (s.Rational(6,5),1,[5],[1,0])], [0,1,2])
    check_spine(D,labels,vec([5]),[0])
    value = check_dual(D,0,vec([5]),vec([s.Rational(7,4),0]),
        [[s.Rational(4,5)],[-s.Rational(4,5)],[0]],
        [[-s.Rational(3,5),0],[-s.Rational(3,5),0],[0,0]], [0,0,s.Rational(6,5)], s.Rational(54,5))
    reports.append({"case":"rational positive-spine two-program optimum", "value":str(value)})
    D2, labs2 = data([
        (s.Rational(15,8),0,[2],[7,4]),(s.Rational(15,8),0,[8],[7,4]),
        (s.Rational(5,2),0,[2],[3,8]),(s.Rational(5,2),0,[8],[3,8]),
        (5,1,[5],[1,0])], [0,1,2,3])
    check_spine(D2,labs2,vec([5]),[0])
    value = check_dual(D2,0,vec([5]),vec([3,4]),
        [[s.Rational(9,8)],[-s.Rational(9,8)],[s.Rational(3,2)],[-s.Rational(3,2)],[0]],
        [[-s.Rational(3,2),0],[-s.Rational(3,2),0],[0,-2],[0,-2],[0,0]],
        [0,0,0,0,5], s.Rational(295,4))
    reports.append({"case":"two-dimensional noncollinear normal data", "value":str(value)})
    for aw, failed, name in [(1,[],"atom at exact threshold"),(2,[],"strict atom certificate"),(s.Rational(4,5),[0],"atom with nonzero tangential gradient")]:
        Da, la = data([(aw,0,[0],[0]),(1,0,[3],[4])],[0,1,2])
        g,a,b=check_spine(Da,la,vec([0]),failed)
        if aw==1:
            for t in [0,s.Rational(1,7),s.Rational(2,3),1]:
                zero(exact_loss(Da,0,vec([3*t]),vec([4*t]))-5)
        if aw==2:
            positive(a*a-g.dot(g)-b[0]**2)
        reports.append({"case":name,"failed_pages":failed,"g":str(g[0]),"atom_mass":str(a)})
    Dz,lz=data([(0,0,[0],[1]),(0,1,[4],[2])],[0,1,2])
    check_spine(Dz,lz,vec([13]),[])
    zero(exact_loss(Dz,2,vec([-11]),vec([7])))
    reports.append({"case":"all zero weights","value":"0 for every candidate"})
    # Corrupt a feasible dual: a certificate checker must not accept plausible
    # numerical output or an incorrect stationary vector.
    rejected=0
    for alpha in [[[s.Rational(4,5)],[-s.Rational(4,5)],[1]], [[2],[-2],[0]]]:
        try:
            check_dual(D,0,vec([5]),vec([s.Rational(7,4),0]),alpha,
                [[-s.Rational(3,5),0],[-s.Rational(3,5),0],[0,0]],[0,0,s.Rational(6,5)],s.Rational(54,5))
        except AssertionError:
            rejected+=1
    assert rejected==2
    reports.append({"case":"tampered dual certificates", "rejected":rejected})
    return {"status":"passed","arithmetic":"exact rational and symbolic radical", "cases":reports}


if __name__ == "__main__":
    print(json.dumps(run(),indent=2))
