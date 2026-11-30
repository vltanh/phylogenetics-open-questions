#!/usr/bin/env python3
"""Exact EDPL for finite mixtures of atoms and scaled integer-Beta densities.

Only the Python standard library is required.  Rational arithmetic is exact.
The statistical laws are inputs; this program does not infer a likelihood.
"""
from __future__ import annotations

from fractions import Fraction as Q
from math import comb, factorial
import json
import sys


def add(a, b):
    c = [Q(0)] * max(len(a), len(b))
    for i, x in enumerate(a):
        c[i] += x
    for i, x in enumerate(b):
        c[i] += x
    return c


def mul(a, b):
    c = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def scale(a, s):
    return [s*x for x in a]


def value(a, x):
    z = Q(0)
    for c in reversed(a):
        z = z*x+c
    return z


def primitive(a):
    return [Q(0)] + [x/(i+1) for i, x in enumerate(a)]


def integrate(a, lo, hi):
    p = primitive(a)
    return value(p, hi)-value(p, lo)


def affine_power(a, b, n):
    return [Q(comb(n, k))*a**(n-k)*b**k for k in range(n+1)]


def beta_polynomial(lo, hi, a, b, mass):
    """Density mass/B(a,b)/(hi-lo)^(a+b-1)*(x-lo)^(a-1)*(hi-x)^(b-1)."""
    if not isinstance(a, int) or isinstance(a, bool) or a < 1:
        raise ValueError('Beta shape a must be a positive integer')
    if not isinstance(b, int) or isinstance(b, bool) or b < 1:
        raise ValueError('Beta shape b must be a positive integer')
    if not lo < hi:
        raise ValueError('Beta interval must have positive length')
    factor = Q(factorial(a+b-1), factorial(a-1)*factorial(b-1))
    return scale(mul(affine_power(-lo, Q(1), a-1),
                     affine_power(hi, Q(-1), b-1)),
                 mass*factor/(hi-lo)**(a+b-1))


def summarize(length, atoms=(), betas=()):
    """Return raw mass, first moment, and raw Gini pair integral on one edge.

    atoms: (coordinate, mass); betas: (lo, hi, a, b, mass).
    Raw Gini is p^2 times the conditional Gini when total edge mass p > 0.
    """
    length = Q(length)
    if length <= 0:
        raise ValueError('Contract zero-length edges before calling summarize')
    at = {}
    polynomials = []
    points = {Q(0), length}
    expected_mass = expected_first = Q(0)
    for x, m in atoms:
        x, m = Q(x), Q(m)
        if not 0 <= x <= length or m < 0:
            raise ValueError('Invalid atom position or mass')
        at[x] = at.get(x, Q(0))+m
        points.add(x)
        expected_mass += m
        expected_first += m*x
    for lo, hi, a, b, m in betas:
        lo, hi, m = Q(lo), Q(hi), Q(m)
        if not 0 <= lo < hi <= length or m < 0:
            raise ValueError('Invalid Beta interval or mass')
        rho = beta_polynomial(lo, hi, a, b, m)
        polynomials.append((lo, hi, rho))
        points.update((lo, hi))
        expected_mass += m
        expected_first += m*(lo+(hi-lo)*Q(a, a+b))
    points = sorted(points)
    past_mass = past_first = gini = Q(0)
    for j, x in enumerate(points):
        m = at.get(x, Q(0))
        gini += 2*m*(x*past_mass-past_first)
        past_mass += m
        past_first += m*x
        if j+1 == len(points):
            continue
        y = points[j+1]
        rho = [Q(0)]
        for lo, hi, poly in polynomials:
            if lo <= x and y <= hi:
                rho = add(rho, poly)
        cdf = primitive(rho)
        cdf[0] += past_mass-value(cdf, x)
        first_cdf = primitive([Q(0)]+rho)
        first_cdf[0] += past_first-value(first_cdf, x)
        gap = add([Q(0)]+cdf, scale(first_cdf, Q(-1)))
        gini += 2*integrate(mul(rho, gap), x, y)
        past_mass = value(cdf, y)
        past_first = value(first_cdf, y)
    assert past_mass == expected_mass and past_first == expected_first
    assert 0 <= gini <= 2*past_first*(length*past_mass-past_first)/length
    return past_mass, past_first, gini


def tree_from_summaries(parent, lengths, summaries):
    """O(number of edges) arithmetic operations after obtaining edge summaries.

    Vertex 0 is root; each parent index precedes its child.  summaries[v] is for
    the edge entering v.  All mixture mass is assigned to incoming edges, and
    an atom at a vertex may be assigned to any incident edge endpoint.
    """
    n = len(parent)
    if n < 2 or parent[0] is not None or len(lengths) != n or len(summaries) != n:
        raise ValueError('Expected a rooted tree with at least one edge')
    lengths = [Q(x) for x in lengths]
    summaries = [tuple(Q(x) for x in s) for s in summaries]
    if lengths[0] != 0 or summaries[0] != (Q(0), Q(0), Q(0)):
        raise ValueError('Root length and summary must be zero')
    for v in range(1, n):
        if not isinstance(parent[v], int) or isinstance(parent[v], bool) or not 0 <= parent[v] < v:
            raise ValueError('Each parent must precede its child')
        p, first, gini = summaries[v]
        length = lengths[v]
        if length <= 0 or p < 0 or not 0 <= first <= p*length:
            raise ValueError('Invalid edge summary')
        upper = 2*first*(p*length-first)/length
        if not 0 <= gini <= upper:
            raise ValueError('Gini summary violates its sharp interval')
    total = sum((s[0] for s in summaries), Q(0))
    if total != 1:
        raise ValueError('Total edge mass must equal one')
    distal = [Q(0)]*n
    mean_distance = correction = upper_correction = Q(0)
    for v in range(n-1, 0, -1):
        p, first, gini = summaries[v]
        length, b = lengths[v], distal[v]
        mean = first/p if p else Q(0)
        mean_distance += 2*(mean*(b+p)*(total-b-p)+(length-mean)*b*(total-b))
        correction += gini
        upper_correction += 2*first*(p*length-first)/length
        distal[parent[v]] += b+p
    assert distal[0] == total
    scale_length = sum(lengths, Q(0))
    return {
        'distance': mean_distance+correction,
        'mean_point_distance': mean_distance,
        'exact_correction': correction,
        'upper_distance': mean_distance+upper_correction,
        'edpl': (mean_distance+correction)/scale_length,
        'upper_edpl': (mean_distance+upper_correction)/scale_length,
    }


def run(data):
    parent, lengths = data['parent'], data['length']
    profiles = data['profiles']
    if len(profiles) != len(parent):
        raise ValueError('One profile per vertex is required')
    if profiles[0].get('atoms') or profiles[0].get('betas'):
        raise ValueError('Assign root atoms to an incident edge at coordinate zero')
    sums = [(Q(0), Q(0), Q(0))]
    for v in range(1, len(parent)):
        sums.append(summarize(lengths[v], profiles[v].get('atoms', []),
                              profiles[v].get('betas', [])))
    return tree_from_summaries(parent, lengths, sums)


if __name__ == '__main__':
    data = json.load(open(sys.argv[1])) if len(sys.argv) > 1 else {
        'parent': [None, 0], 'length': [0, 1],
        'profiles': [{}, {'betas': [[0, 1, 2, 1, 1]]}],
    }
    print(json.dumps({k: str(v) for k, v in run(data).items()}, indent=2))
