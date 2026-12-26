#!/usr/bin/env python3
"""Exact-rational population-moment inverse. This is reference code, not verified software.
Input JSON fields: edge, wedge, triangle, star3, path3, cycle4; optional `stars`,
raw k-star moments starting at k=0, through some even order 2r. Fractions may be
JSON integers or strings 'numerator/denominator'. No sampling-error model is assumed.
"""
from fractions import Fraction as F
from math import comb
import argparse
import json


def solve_linear(a, b):
    n = len(b)
    m = [[F(x) for x in row] + [F(y)] for row, y in zip(a, b)]
    for j in range(n):
        k = next((k for k in range(j, n) if m[k][j]), None)
        if k is None:
            raise ValueError('singular moment matrix')
        m[j], m[k] = m[k], m[j]
        d = m[j][j]
        m[j] = [x / d for x in m[j]]
        for k in range(n):
            if k != j:
                d = m[k][j]
                m[k] = [x - d * y for x, y in zip(m[k], m[j])]
    return [row[-1] for row in m]


def recover(data):
    e, w, t, s, p, c = [F(data[k]) for k in
                        ('edge', 'wedge', 'triangle', 'star3', 'path3', 'cycle4')]
    v = w - e * e
    out = {'degree_variance': v}
    if v < 0:
        raise ValueError('negative degree variance is outside the population model')
    if v:
        beta = (s - p) / v
        out['branch'] = 'nonuniform'
    else:
        t3, t4 = t - e ** 3, c - e ** 4
        if not t3 or t4 <= 0:
            raise ValueError('degenerate or incompatible uniform population moments')
        beta = e - t4 / t3
        out['branch'] = 'uniform'
        out['uniform_groups'] = 1 + t3 ** 4 / t4 ** 3
    c2 = w - 2 * beta * e + beta * beta
    c3 = t - 3 * beta * w + 3 * beta * beta * e - beta ** 3
    if c2 <= 0 or not c3:
        raise ValueError('zero contrast or incompatible centered moments')
    delta = c3 / c2
    alpha = beta + delta
    if not 0 <= alpha <= 1 or not 0 <= beta <= 1:
        raise ValueError('recovered edge probabilities outside [0,1]')
    out.update(alpha=alpha, beta=beta, delta=delta,
               centered_wedge=c2, centered_triangle=c3)
    if 'stars' in data:
        stars = list(map(F, data['stars']))
        if not stars or stars[0] != 1:
            raise ValueError('stars must start with normalized zeroth moment 1')
        z = [sum(F(comb(k, j)) * (-beta) ** (k - j) * stars[j]
                 for j in range(k + 1)) / delta ** k for k in range(len(stars))]
        out['size_biased_moments'] = z
        # Find a squared-annihilator certificate. A degree-r polynomial P whose
        # Hankel residual E[P(X)^2] vanishes has all positive-law support in its roots.
        for r in range(1, (len(z) - 1) // 2 + 1):
            try:
                co = solve_linear([[z[i+j] for j in range(r)] for i in range(r)],
                                  [-z[i+r] for i in range(r)]) + [F(1)]
            except ValueError:
                continue
            residual = sum(co[i] * co[j] * z[i+j]
                           for i in range(r+1) for j in range(r+1))
            if residual == 0:
                out['distinct_mass_count'] = r
                out['annihilator_coefficients_ascending'] = co
                out['squared_annihilator_residual'] = residual
                # B/A is the Stieltjes transform sum_a mass(a)/(z-a).
                numerator = [sum(co[j] * z[j-l-1] for j in range(l+1,r+1))
                             for l in range(r)]
                out['stieltjes_numerator_ascending'] = numerator
                out['atom_mass_formula'] = 'B(a)/A_prime(a), for each root a of A'
                out['group_multiplicity_formula'] = 'B(a)/(a*A_prime(a))'
                if co[0]:
                    out['groups'] = -numerator[0] / co[0]
                else:
                    raise ValueError('zero support atom is outside the positive-proportion model')
                break
        else:
            out['support_status'] = 'No exact finite-support certificate at supplied order'
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', help='JSON moment file')
    args = ap.parse_args()
    with open(args.input) as f:
        data = json.load(f)
    print(json.dumps(recover(data), default=str, indent=2))

if __name__ == '__main__':
    main()
