#!/usr/bin/env python3
"""Exact symbolic checks; these do not compile or validate the Lean proofs.

The connection calculation is independent of the normal-projection/Gauss
calculation used in the paper. All sampled inputs are exact rational numbers.
"""
import json
from pathlib import Path
import sympy as s

E = []
for i, j in [(0, 1), (0, 2), (1, 2)]:
    z = s.zeros(3)
    z[i, j] = z[j, i] = 1
    E.append(z)


def diagonal(A):
    return s.Matrix([A[i, i] for i in range(3)])


def geometry(x):
    a, b, c = x
    P = s.Matrix([[1, a, b], [a, 1, c], [b, c, 1]])
    Q = P.inv()
    H = P.multiply_elementwise(P)
    Hi = H.inv()

    def g(U, V):
        return s.trace(Q * U * Q * V)

    def gauss(U, V):
        C = Q * U * Q * V - Q * V * Q * U
        aa, bb, cc = diagonal(U * Q * U), diagonal(V * Q * V), diagonal(U * Q * V)
        return s.factor(s.trace(C * C) / 4 + (aa.T * Hi * bb)[0] - (cc.T * Hi * cc)[0])

    def gram(U, V):
        return s.factor(g(U, U) * g(V, V) - g(U, V) ** 2)

    def dg(W, U, V):
        return -s.trace(Q * W * Q * U * Q * V + Q * U * Q * W * Q * V)

    def ddg(W, Z, U, V):
        # Differentiate each occurrence of Q, using DQ[Z] = -Q Z Q.
        words = [(W, U, V), (U, W, V)]
        total = 0
        for word in words:
            for position in range(3):
                factors = []
                for k, A in enumerate(word):
                    factors.extend([Q, Z] if k == position else [])
                    factors.extend([Q, A])
                product = s.eye(3)
                for factor in factors:
                    product = product * factor
                total += s.trace(product)
        return total

    def connection(U, V):
        G = s.Matrix(3, 3, lambda i, j: g(E[i], E[j]))
        def lower(A, B):
            return s.Matrix([(dg(A, B, F) + dg(B, A, F) - dg(F, A, B)) / 2 for F in E])
        uv, uu, vv = lower(U, V), lower(U, U), lower(V, V)
        return s.factor(ddg(U, V, U, V) - (ddg(V, V, U, U) + ddg(U, U, V, V)) / 2
                        + (uv.T * G.inv() * uv)[0] - (uu.T * G.inv() * vv)[0])

    return P, Q, H, Hi, g, gauss, gram, connection


def bivector_matrix(f):
    a, b, c = f(E[0], E[1]), f(E[0], E[2]), f(E[1], E[2])
    d = s.factor((f(E[0], E[1] + E[2]) - a - b) / 2)
    h = s.factor((f(E[0] - E[2], E[1]) - a - c) / 2)
    j = s.factor((f(E[0] + E[1], E[2]) - b - c) / 2)
    return s.Matrix([[a, d, h], [d, b, j], [h, j, c]])


def check():
    r = s.symbols('r', real=True)
    P, Q, H, Hi, g, gauss, gram, _ = geometry((r, r, r))
    assert s.simplify(P * Q - s.eye(3)) == s.zeros(3)
    assert s.simplify(H * Hi - s.eye(3)) == s.zeros(3)
    R, G = bivector_matrix(gauss), bivector_matrix(gram)
    lower = -(32*r**4 + 35*r**3 + 25*r**2 + 5*r - 1) / (8*(r+1)**3*(2*r*r+1))
    upper = (r-1)*(2*r*r-1)*(4*r*r+7*r+1) / (8*(r+1)**2*(2*r*r+1)**2)
    axis = s.Matrix([1, -1, 1])
    for w, k in [(axis, lower), (s.Matrix([1, 1, 0]), upper), (s.Matrix([0, 1, 1]), upper)]:
        assert s.simplify(R*w - k*G*w) == s.zeros(3, 1)
    gap = 3*r*(2*r+1)*(3*r**4+2*r**3+2*r*r+1)/(2*(r+1)**3*(2*r*r+1)**2)
    assert s.factor(upper-lower-gap) == 0
    assert R.subs(r, 0) == s.eye(3)/2
    assert G.subs(r, 0) == s.eye(3)*4
    assert s.limit(lower, r, 0) == s.Rational(1, 8)
    assert s.limit(upper, r, 0) == s.Rational(1, 8)
    assert s.limit(lower, r, 1, dir='-') == -s.Rational(1, 2)
    assert s.limit(upper, r, 1, dir='-') == 0

    # Entire arbitrary-plane polynomial identity at independence.
    u = s.symbols('u0:3'); v = s.symbols('v0:3')
    U = sum((u[i]*E[i] for i in range(3)), s.zeros(3))
    V = sum((v[i]*E[i] for i in range(3)), s.zeros(3))
    at_zero = geometry((0, 0, 0))
    assert s.expand(at_zero[5](U, V) - at_zero[6](U, V)/8) == 0

    # Independent exact Christoffel calculation in correlation coordinates.
    comparisons = 0
    for a, b, c in [(s.Rational(1, d), s.Rational(2, d), s.Rational(3, d)) for d in (5, 7, 11, 23)]:
        x = (a*b, a*c, b*c)
        *_, ga, gr, co = geometry(x)
        for uu, vv in [((1,0,0),(0,1,0)), ((1,2,0),(0,1,3)), ((1,-1,2),(2,0,1))]:
            U = sum((uu[i]*E[i] for i in range(3)), s.zeros(3))
            V = sum((vv[i]*E[i] for i in range(3)), s.zeros(3))
            assert ga(U,V) == co(U,V)
            assert gr(U,V) > 0
            comparisons += 1

    # Boundary path metric separates into independent one-dimensional factors.
    a, b = s.symbols('a b', real=True)
    P = s.Matrix([[1,a,a*b],[a,1,b],[a*b,b,1]])
    Q=P.inv(); A=P.diff(a); B=P.diff(b)
    assert s.factor(s.trace(Q*A*Q*B)) == 0
    assert s.factor(s.trace(Q*A*Q*A)-2*(1+a*a)/(1-a*a)**2) == 0
    assert s.factor(s.trace(Q*B*Q*B)-2*(1+b*b)/(1-b*b)**2) == 0

    result = {'independent_connection_comparisons': comparisons,
              'symbolic_spectrum': 'passed', 'arbitrary_plane_identity_at_I': 'passed',
              'flat_boundary_metric': 'passed', 'lean_compiled': False}
    print(json.dumps(result, indent=2))
    return result


if __name__ == '__main__':
    check()
