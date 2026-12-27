"""Exact model discrimination from blocks of Jukes-Cantor site pairs."""

from fractions import Fraction as Q
from itertools import product
from math import comb
from time import perf_counter

from integrate import Factor, eliminate


def jc(t, a, b):
    return (t if a == b else 0) + (1-t)/4


def emission(hgt, x, y):
    """Uniform ancestral state and an instantaneous edge from donor to recipient."""
    tr = lambda i, j: jc(Q(1, 2), i, j)
    return sum(
        tr(r, a) * tr(a, x) * (tr(a, y) if hgt else sum(tr(r, b)*tr(b, y) for b in range(4))) / 4
        for r, a in product(range(4), repeat=2)
    )


def moments(d, shape):
    """Moments of an inheritance probability of mean one half."""
    if shape == "fixed":
        return [Q(1, 2)**k for k in range(d+1)]
    if shape == "ends":
        return [Q(1)] + [Q(1, 2)]*d
    m = [Q(1)]
    for j in range(d):
        m.append(m[-1] * Q(shape+j, 2*shape+j))
    return m


def counts(d, shape, a, b):
    """Probability of k agreements for conditional agreement probability a+bG."""
    m = moments(d, shape)
    x = [a**k for k in range(d+1)]
    w = [m[k]*b**k for k in range(d+1)]
    h = [sum(comb(k, j)*x[k-j]*w[j] for j in range(k+1)) for k in range(d+1)]
    result = [Q(0)]*(d+1)
    for k in reversed(range(d+1)):
        result[k] = comb(d, k)*h[k]
        h = [l-r for l, r in zip(h, h[1:])]
    assert min(result) >= 0 and sum(result) == 1
    return result


def tv(x, y):
    return sum(abs(l-r) for l, r in zip(x, y, strict=True)) / 2


def verify():
    outcomes = list(product(range(4), repeat=2))
    zero, one = ({xy: emission(bit, *xy) for xy in outcomes} for bit in (0, 1))
    tree = {xy: jc(Q(5, 32), *xy)/4 for xy in outcomes}
    assert sum(zero.values()) == sum(one.values()) == sum(tree.values()) == 1
    for xy in outcomes:
        assert zero[xy] == jc(Q(1, 16), *xy)/4
        assert one[xy] == jc(Q(1, 4), *xy)/4
        assert tree[xy] == (zero[xy] + one[xy])/2
    a = sum(zero[i, i] for i in range(4))
    b = sum(one[i, i] for i in range(4)) - a
    assert (a, b) == (Q(19, 64), Q(9, 64))
    sites = {xy: Factor((0,), {(0,): zero[xy], (1,): one[xy]}) for xy in outcomes}
    rule = {0: {Q(1, 3): Q(1, 2), Q(2, 3): Q(1, 2)}}
    gap = Q(0)
    totals = [Q(0)]*3
    for x, y in product(outcomes, repeat=2):
        v, width = eliminate([sites[x], sites[y]], rule, [0])
        assert width == 1
        gap += abs(v-tree[x]*tree[y])/2
        totals[(x[0] == x[1])+(y[0] == y[1])] += v
    assert gap == Q(9, 8192) and totals == counts(2, 4, a, b)
    for d in (2, 8, 32, 128):
        start = perf_counter()
        base = counts(d, "fixed", a, b)
        latent = counts(d, "fixed", Q(0), Q(1))
        accuracy = []
        for shape in (4, 1, Q(1, 2), "ends"):
            distance = tv(base, counts(d, shape, a, b))
            assert distance <= tv(latent, counts(d, shape, Q(0), Q(1)))
            if d == 2:
                assert distance == 2*b**2*(moments(2, shape)[2]-Q(1, 4))
            accuracy.append(f"{float((1+distance)/2):.6f}")
        print(d, *accuracy, f"{perf_counter()-start:.4f} s")


if __name__ == "__main__":
    verify()
