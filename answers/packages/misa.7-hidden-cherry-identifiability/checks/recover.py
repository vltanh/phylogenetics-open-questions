#!/usr/bin/env python3
"""Exact polynomial interpolation and high-precision hidden-cherry recovery.

Inputs to interpolate are powered MISA observations y=(1-delta)^k at distinct
known attenuations z=exp(-4r/3). This is a research prototype, not certified
floating-point inference on noisy data. Only Python's standard library is used.
"""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import comb


def response(k, u, a, b, z):
    p = a*b
    return 2*((1+3*u*a*z)**k + (1+3*u*b*z)**k - (1+3*u*p*z)**k) / (3*4**k-(1+3*p)**k)


def coefficients(k, u, a, b):
    p = a*b
    scale = 2/(3*4**k-(1+3*p)**k)
    return [scale*comb(k,j)*3**j*u**j*(a**j+b**j-p**j) for j in range(k+1)]


def interpolate(xs, ys):
    """Newton divided differences, then power basis: O(n^2) field operations."""
    if not xs or len(xs) != len(ys) or len(set(xs)) != len(xs):
        raise ValueError("Need equally many observations and distinct nonempty nodes")
    dd = [F(y) for y in ys]
    xs = [F(x) for x in xs]
    n = len(xs)
    for order in range(1, n):
        for j in range(n-1, order-1, -1):
            dd[j] = (dd[j]-dd[j-1])/(xs[j]-xs[j-order])
    poly = [dd[-1]]
    for j in range(n-2, -1, -1):
        out = [F(0)]*(len(poly)+1)
        for i, value in enumerate(poly):
            out[i] -= xs[j]*value
            out[i+1] += value
        out[0] += dd[j]
        poly = out
    return poly


def decimal(x):
    x = F(x)
    return Decimal(x.numerator)/Decimal(x.denominator)


def recover_from_coefficients(k, coeffs, precision=100):
    """Closed-form inverse; coefficients exact, root evaluation high precision."""
    if k < 2 or len(coeffs) < 3:
        raise ValueError("Identifiability needs k >= 2 and three coefficients")
    with localcontext() as ctx:
        ctx.prec = precision
        c0, c1, c2 = map(decimal, coeffs[:3])
        p = ((Decimal(3)*Decimal(4)**k-Decimal(2)/c0)**(Decimal(1)/k)-1)/3
        A = c1/(3*k*c0)
        B = c2/(9*comb(k,2)*c0)
        rad = A*A + 2*(A*A-B)/p
        if rad < 0:
            raise ValueError("No admissible inverse: negative stem discriminant")
        u = (A+rad.sqrt())/2
        s = p+A/u
        disc = s*s-4*p
        # Rounding may give a small negative value at the equal-pendant boundary.
        tolerance = Decimal(10)**(-precision+15)
        if -tolerance < disc < 0:
            disc = Decimal(0)
        if disc < 0:
            raise ValueError("No real pendant attenuations")
        a, b = (s+disc.sqrt())/2, (s-disc.sqrt())/2
        if not (0 < u <= 1 and 0 < b <= a <= 1):
            raise ValueError("Recovered parameters are outside the admissible region")
        return +u, +a, +b


def equal_radius_witness(k, steps=60):
    """Rational bracket for the all-k nonidentifiability construction."""
    z = F(9,10)
    target = response(k, z, z, z, z)
    lo, hi = F(2,5), F(9,10)
    a, b = F(19,20), F(81,95)
    if not response(k, lo, a, b, z) < target < response(k, hi, a, b, z):
        raise AssertionError("The symbolic bracket failed")
    for _ in range(steps):
        mid = (lo+hi)/2
        if response(k, mid, a, b, z) < target:
            lo = mid
        else:
            hi = mid
    return lo, hi


if __name__ == "__main__":
    k = 21
    u, a, b = F(4,5), F(9,10), F(3,4)
    xs = [F(i+1,k+2) for i in range(k+1)]
    ys = [response(k,u,a,b,z) for z in xs]
    fitted = interpolate(xs, ys)
    print("Recovered attenuations:", *(f"{v:.24f}" for v in recover_from_coefficients(k,fitted)))
    lo, hi = equal_radius_witness(k)
    print("All-k equal-radius collision stem bracket:", f"{decimal(lo):.24f}", f"{decimal(hi):.24f}")
