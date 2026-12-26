"""Exact scalar-kernel comparison and numerical evaluation of the limiting corrections."""

from collections import Counter
from fractions import Fraction as Q
from math import comb, exp, factorial, sqrt


def kernel(k):
    c = [Q(1)]
    for j in range(1, k + 1):
        c.append(Q((j+1)*comb(2*j, j), 2**j) + sum(
            Q(t*comb(2*t, t), 2**t) * c[j-t] for t in range(1, j)
        ))
    return c


def comparison(n):
    """Return n! A_(n-1). Use the open-port height as the polynomial degree."""
    if n < 1:
        raise ValueError("expected positive leaf count")
    m = n - 1
    c = kernel(2*m)
    p = {(0, 0): Q(1)}
    for j in range(1, m+1):
        out = Counter()
        for (k, h), weight in p.items():
            current = Counter({h: 1})
            for t in range(2*m - k + 1):
                future = Counter()
                for r, size in current.items():
                    if k+t-r >= 2*j:
                        out[k+t, r] += weight * size * c[t]
                    if k+t+r < 2*m:
                        future[r+1] += size
                    if r:
                        future[r-1] += size * r
                current = future
        p = out
    return factorial(n) * p[2*m, 0]


def correction(t, f, e):
    return (t*(t-1) + Q(1, 2) + Q(1, 2*(2*t-3)) + (f+e)*(t-1) + f*e) / (
        (t+f)*(2*t-1)
    )


def integral(limit=128, steps=1024):
    """Composite Simpson quadrature with removable pole factors cancelled."""
    def root(fn, a, b):
        for _ in range(64):
            mid = (a+b) / 2
            if fn(mid) > 0:
                b = mid
            else:
                a = mid
        return (a+b) / 2

    rho = root(lambda x: x - (1-2*x)**1.5, 0, 0.5)
    xi = root(lambda x: x*(1+(1-2*x)**1.5) - (1-2*x)*((1-2*x)**1.5 - x), 0, rho)
    terms = [
        (t, f, (t+f)*comb(2*t, t)*comb(t, 2)/2**t,
         float(correction(t, f, 0)), float(correction(t, f, 1)))
        for t in range(2, limit+1) for f in (0, 1)
    ]
    a = b = 0.0
    dx = (rho-xi)/(2*steps)
    for i in range(2*steps+1):
        x = xi + i*dx
        s = sqrt(1-2*x)
        d = s**3 - x
        h = 1 + s**3
        empty = d/s**2
        factor = s**4 * (2*(3*s+1)*h - 3*s*d)/h**3
        q = dx/3 * (1 if i in (0, 2*steps) else 2 if i%2 == 0 else 4)
        for t, f, w, no, yes in terms:
            gain = (1-empty)*s**3 if not f else d*s
            amount = q * factor * x**(t-2) * w * gain
            a += amount
            b += amount * ((1-empty)*no + empty*yes)
    return a, b


if __name__ == "__main__":
    a, b = integral()
    print("A", a, "B", b, "full / relaxed", exp(b-a), "maximal / full", exp(-b))
