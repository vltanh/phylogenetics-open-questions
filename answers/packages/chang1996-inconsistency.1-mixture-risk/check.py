"""Reproduce the finite error windows and the quartet certificate using fractions."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod
from pathlib import Path
import json


def window(n, m, p, error):
    targets = [(t, k) for t in range(n, m+1) for k in range(t+1) if error(t, k)]

    def prefix(i, j):
        a, b = i
        t, k = j
        if b > k or a-b > t-k:
            return F(0)
        return F(comb(k, b)*comb(t-k, a-b), comb(t, a))

    u = {}
    for j in targets:
        u[j] = 1 - sum(value*prefix(i, j) for i, value in u.items())
        assert 0 <= u[j] <= 1
    mass = {(t, k): comb(t, k)*p**k*(1-p)**(t-k) for t, k in targets}
    last = dict.fromkeys(targets, F(0))
    first = last.copy()
    any_hit = F(0)
    for word in product((0, 1), repeat=m):
        weight = prod(p if x else 1-p for x in word)
        hits = [(t, sum(word[:t])) for t in range(n, m+1) if error(t, sum(word[:t]))]
        if hits:
            any_hit += weight
            first[hits[0]] += weight
            last[hits[-1]] += weight
    for i in targets:
        assert first[i] == u[i]*mass[i]
        assert mass[i] == sum(prefix(i, j)*last[j] for j in targets)
    assert any_hit == sum(u[j]*mass[j] for j in targets)
    return str(any_hit)


def certificate():
    states = range(4)
    t = (F(7, 8), F(7, 8)**16)
    m = sum(t)/2
    delta, s, eps = F(1, 50), F(1, 5000), F(1, 21000)

    def K(r, x, y):
        return (1-r)/4 + r*(x == y)

    def pair(r, x, y, v):
        return K(r, x, y)*K(r, x, v)

    star, fit = {}, {}
    G, V = F(0), F(0)
    for x, y, v in product(states, repeat=3):
        p = sum(pair(r, x, y, v) for r in t)/8
        L = pair(m, x, y, v)
        J = sum(pair(m, z, y, v) for z in states)/4
        Z = J/L-1
        star[x, y, v] = p
        fit[x, y, v] = L*(1+delta*Z)/4
        G += p*Z
        V += p*Z**2
    assert sum(star.values()) == sum(fit.values()) == 1
    cross = sum(r*r for r in t)/2
    D = 4*m/((1-m)*(1+3*m))
    assert G == F(3, 4)*D**2*(cross-m*m)
    assert G > F(13, 50) and V < F(7, 2)
    floor = (1-delta)*(1-m)**2*s**2/4**5
    assert floor > F(1, 2**37)
    mass = F(0)
    for a, b, c, d in product(states, repeat=4):
        W = sum(K(1-s, x, a)*K(1-s, x, c)*K(1-delta, x, z)*pair(m, z, b, d)
                for x, z in product(states, repeat=2))/4
        mass += W
        assert W >= floor
        if a == c:
            assert W >= fit[a, b, d]*(1-s)**2
    assert mass == 1
    h = delta*G-2*delta**2*V-2*s/(1-s)
    assert h > F(19, 10000)
    gap = (1-eps)*F(19, 10000)-37*eps
    distance = (1-2*eps)*cross-m*m
    assert gap > 0 and distance > 0
    return dict(m=str(m), G=str(G), V=str(V), floor=str(floor),
                likelihood_margin=str(gap), distance_product_margin=str(distance),
                short_length_bound=str(eps/16))


def calculate():
    errors = {"tie": lambda t, k: 2*k == t, "majority": lambda t, k: 2*k > t}
    rates = [F(0), F(1, 3), F(1, 2), F(1)]
    return dict(quartet=certificate(),
                windows={name: {str(p): window(3, 10, p, rule) for p in rates}
                         for name, rule in errors.items()})


if __name__ == "__main__":
    assert calculate() == json.loads(Path(__file__).with_name("results.json").read_text())
    print("Exact window and quartet checks passed.")
