"""Finite four-point optimization and point stickiness for small rational samples."""

from fractions import Fraction as Q
from itertools import combinations, product

from candidate import distance, loss
from compute import diff, dot, optimize
from star import exact


def quartet_sums(n):
    edges = tuple(combinations(range(n), 2))
    for a, b, c, d in combinations(range(n), 4):
        yield tuple(tuple(int(e in pairs) for e in edges) for pairs in (
            ((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))))


def palm_vector(n, coordinates):
    if type(n) is not int or n < 3:
        raise ValueError("at least three leaves required")
    edges = tuple(combinations(range(n), 2))
    y = {e: exact(x) for e, x in zip(edges, coordinates, strict=True)}
    for quartet in quartet_sums(n):
        sums = sorted(dot(a, y.values()) for a in quartet)
        if sums[-1] != sums[-2]:
            raise ValueError("four-point condition violated")
    return y


def read_palm(spec):
    n = spec["leaves"]
    sample, support = [], []
    for i, row in enumerate(spec["observations"]):
        p = exact(row.get("weight", 1))
        y = palm_vector(n, row["coordinates"])
        if p < 0:
            raise ValueError("negative observation weight")
        if p:
            support.append(i)
            sample.append((p, y))
    if not sample:
        raise ValueError("positive total weight required")
    return n, sample, support


def minus(a, b):
    return tuple(v - w for v, w in zip(a, b, strict=True))


def cones(n):
    """One possibly smaller sum per quartet. Row signs are <= throughout."""
    sums = tuple(quartet_sums(n))
    for choices in product(range(3), repeat=len(sums)):
        rows = []
        for triple, index in zip(sums, choices, strict=True):
            low, high, other = (triple[(index + i) % 3] for i in range(3))
            rows.extend([minus(low, high), minus(high, other), minus(other, high)])
        yield choices, tuple(rows)


def negative(rows, c):
    """Find x with A x <= 0 and c x < 0 by exact phase I with Bland's pivot rule."""
    n = len(c)
    # Write x = x+ - x-, then impose t = 1 + c x + s with t and s nonnegative.
    slack = 2 * n + len(rows)
    t = slack + 1
    table = {}
    for i, a in enumerate(rows):
        table[2 * n + i] = Q(), {j: Q(v) for j, v in enumerate(minus((0,) * n, a) + a) if v}
    table[t] = Q(1), {j: Q(v) for j, v in enumerate(c + minus((0,) * n, c)) if v}
    table[t][1][slack] = Q(1)
    while t in table and table[t][0]:
        incoming = min((j for j, v in table[t][1].items() if v < 0), default=None)
        if incoming is None:
            return None
        _, outgoing = min((-b / a[incoming], i) for i, (b, a) in table.items()
                          if a.get(incoming, 0) < 0)
        b, a = table.pop(outgoing)
        scale = a.pop(incoming)
        row = {j: -v / scale for j, v in a.items()}
        row[outgoing] = 1 / scale
        rhs = -b / scale
        for i, (d, coeff) in table.items():
            if not (factor := coeff.pop(incoming, 0)):
                continue
            for j, v in row.items():
                if (entry := coeff.get(j, 0) + factor * v):
                    coeff[j] = entry
                else:
                    coeff.pop(j, None)
            table[i] = d + factor * rhs, coeff
        table[incoming] = rhs, row
    values = [table[j][0] if j in table else Q() for j in range(2 * n)]
    x = minus(values[:n], values[n:])
    if dot(c, x) >= 0 or any(dot(row, x) > 0 for row in rows):
        raise ArithmeticError("invalid tangent certificate")
    return x


def unit(n, i, sign=1):
    return tuple(sign * int(j == i) for j in range(n))


def nonconstant(rows, d, size):
    for j in range(d):
        for sign in (1, -1):
            x = negative(rows, unit(size, j, sign))
            if x is not None:
                return x
    return None


def tangent_tests(sample, cone, z):
    """Inspect the cone of zero half-slopes at a cone optimum."""
    d = len(z) - 1
    obs = [(p, y, r) for p, y in sample if (r := distance(y, z))]
    m = len(obs)
    atom = m < len(sample)
    size = d + m
    rows = [a[1:] + (0,) * m for a in cone if not dot(a, z.values())]
    for i, (_, y, _) in enumerate(obs):
        residual = [y[e] - z[e] for e in z]
        low = [j for j, value in enumerate(residual) if value == min(residual)]
        high = [j for j, value in enumerate(residual) if value == max(residual)]
        for j, k in product(low, high):
            rows.append(diff(d + 1, j, k) + unit(m, i, -1))
    aggregate = (0,) * d + tuple(p * r for p, _, r in obs)
    if negative(rows, aggregate) is not None:
        raise ArithmeticError("negative slope at a cone optimum")
    rows.append(aggregate)
    zero = nonconstant(rows, d, size)
    fluctuates = None
    flat = None
    if zero is not None:
        for i in range(m):
            fluctuates = negative(rows, unit(size, d + i))
            if fluctuates is not None:
                break
        if not atom:
            flat = nonconstant(rows + [unit(size, d + i) for i in range(m)], d, size)
    answer = {"strict_growth": zero is None, "unique_on_cone": flat is None,
              "persistent_on_cone": fluctuates is None}
    for name, witness in (("zero_slope", zero), ("fluctuating", fluctuates), ("flat", flat)):
        if witness is not None:
            answer[name + "_direction"] = list(map(str, (Q(),) + witness[:d]))
    return answer


def analyze(n, sample, candidate=None, include_duals=False):
    """Return a representative per winning cone, all minimizing cells, and fixed-point tests."""
    optima = [(key, rows, optimize(sample, rows)) for key, rows in cones(n)]
    value = min(opt.value for _, _, opt in optima)
    winners = [(key, rows, opt) for key, rows, opt in optima if opt.value == value]
    z = winners[0][2].point if candidate is None else candidate
    radii = tuple(distance(z, y) for _, y in sample)
    result = {"candidate": list(map(str, z.values())), "loss": str(loss(sample, z)),
              "minimum_loss": str(value), "is_mean": loss(sample, z) == value, "cells": []}
    if include_duals:
        result["certificates"] = [
            {"choices": key, "point": list(map(str, opt.point.values())),
             "radii": list(map(str, opt.radii)), "loss": str(opt.value),
             "dual": [[i, str(t)] for i, t in sorted(opt.dual.items())]}
            for key, _, opt in optima]
    unique = True
    persistent = strict = result["is_mean"]
    for key, rows, opt in winners:
        local = tangent_tests(sample, rows, opt.point)
        result["cells"].append({"choices": key, "point": list(map(str, opt.point.values())),
                                "radii": list(map(str, opt.radii)), **local})
        unique &= local["unique_on_cone"] and distance(winners[0][2].point, opt.point) == 0
        persistent &= local["persistent_on_cone"] and radii == opt.radii
        strict &= local["strict_growth"]
    result.update({"unique_mean": unique, "iid_eventually_mean": persistent,
                   "iid_eventually_unique": unique and persistent and (strict or 0 in radii),
                   "perturbation_sticky": unique and strict})
    return result
