"""Exact Laurent-free polynomial transfer and a direct simulation of every insertion."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import comb, prod


def split_op(poly):
    """Apply L to a polynomial in the monomial basis."""
    out = defaultdict(Fraction)
    for (i, j), c in poly.items():
        for k in range(i):
            inc = c * comb(i, k)
            out[k+1, j] += 2*inc
            out[k, j] -= inc
        for k in range(j):
            inc = c * comb(j, k)
            out[i, k+1] += 2*inc
            out[i, k] -= inc
        for k in range(i+1):
            out[k, i-k] += c * comb(i, k)
    return out


def scaled_difference(s, lam):
    p, c, b = s
    lp = split_op(p)
    for key, term in p.items():
        lp[key] -= lam*term
    return {k:v for k,v in lp.items() if v}, sum(p.values())+(2-lam)*c, -c-lam*b


def projections(poly, degree):
    spectrum = range(max(2, 2*degree+1) + 1)
    for lam in spectrum:
        state, denom = (poly, 0, 0), 1
        for mu in spectrum:
            if mu != lam:
                state = scaled_difference(state, mu)
                denom *= lam-mu
        yield lam, state, denom


@cache
def leaves(t):
    return 1 if not t else leaves(t[0]) + leaves(t[1])


def score(t, f):
    if not t:
        return 0
    a, b = t
    return f(leaves(a), leaves(b)) + score(a, f) + score(b, f)


def step(t):
    yield (t, ())
    if t:
        left, right = t
        for u in step(left):
            yield (u, right)
        for u in step(right):
            yield (left, u)


@cache
def shapes(n):
    if n == 1:
        return {()}
    return {tuple(sorted((x, y))) for i in range(1, n//2+1)
            for x in shapes(i) for y in shapes(n-i)}


def evaluate(poly, a, b):
    return sum(c*a**i*b**j for (i,j), c in poly.items())


def closed(seed, m, modes):
    n = leaves(seed)
    result = Fraction(0)
    for lam, (p, c, b), denominator in modes:
        scale = prod(Fraction(2*r-1+lam, 2*r-1) for r in range(n,m))
        result += scale*(score(seed, lambda a,b: evaluate(p,a,b))+c*n+b)/denominator
    return result


def mean(seed, steps, f):
    if steps == 0:
        return score(seed, f)
    return Fraction(sum(mean(t,steps-1,f) for t in step(seed)),2*leaves(seed)-1)


def QC(n):
    ratio = prod(Fraction(2*r,2*r-1) for r in range(1,n))
    return comb(n+1,2)*ratio-n*(2*n-1)


if __name__ == '__main__':
    js = [lambda a,b: int(a!=b), lambda a,b: abs(a-b), lambda a,b: Fraction(min(a,b),max(a,b))]
    for n in range(1,10):
        for t in shapes(n):
            for f in js:
                def op(a,b):
                    return ((2*a-1)*(f(a+1,b)-f(a,b))+(2*b-1)*(f(a,b+1)-f(a,b))
                            + f(a+b,1))
                assert sum(score(u,f) for u in step(t)) == (2*n-1)*score(t,f)+score(t,op)+n*f(1,1)
    for degree in range(7):
        for i in range(degree//2+1):
            j = degree-i
            poly = defaultdict(int)
            poly[i,j] += 1
            poly[j,i] += 1
            modes = list(projections(poly, degree))
            for n in range(1,7):
                for t in shapes(n):
                    for steps in range(3):
                        actual = mean(t,steps,lambda a,b: evaluate(poly,a,b))
                        assert closed(t,n+steps,modes) == actual, (degree,t,steps)
    quad = {(2,0):1,(1,1):-2,(0,2):1}
    quartic = {(4-i,i):(-1)**i*comb(4,i) for i in range(5)}
    modes = list(projections(quad,2))
    assert all(closed((),n,modes)==QC(n) for n in range(1,51))
    print("One-step identity on all shapes through 9 leaves for 3 non-polynomial scores.")
    print("All symmetric monomials through degree 6, all seeds through 6 leaves, 0–2 steps.")
    print("Quadratic Colless agrees with Bartoszek et al. Theorem 5(a) through 50 leaves.")
    for deg, poly, expected in [
        (2,quad,[0,0,1,0,-3,2]),
        (4,quartic,[0,0,1,0,-12,5,30,-18,-21,15]),
    ]:
        calculated = [Fraction(2*(c+b),den) for _,(_,c,b),den in projections(poly,deg)]
        assert calculated == expected
    print("Both rows of doubled projector values in Corollary 3 match exactly.")
