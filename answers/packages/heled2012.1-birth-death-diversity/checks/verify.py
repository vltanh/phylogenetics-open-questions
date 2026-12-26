#!/usr/bin/env python3
"""Independent numerical audit of the birth-death ASD formula.

Requires Python 3 and mpmath >= 1.3.0. Default: 70 decimal digits, comparison
tolerance 1e-45, leaving 25 guard digits. This is numerical validation, not a
replacement for the Lean proof or an outward-rounded interval implementation.

The time-domain density is transcribed from Gernhard (2008), Theorem 4.1 and
Remark 4.2, with his speciation rank r = k - 1. The beta-integral implementation
independently follows AnalyticDefs.lean. Heled's n=3 formula is Eq. (10) of
arXiv:1104.0727. See ../docs/source-audit.md for model and indexing conventions.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from math import comb, factorial
from pathlib import Path

import mpmath as mp


def rank_weight(n: int, k: int) -> Fraction:
    return Fraction(2 * (n + 1), (n - 1) * k * (k + 1))


def real(q: Fraction) -> mp.mpf:
    return mp.mpf(q.numerator) / q.denominator


def rank_density(n, k, birth, death, t):
    """Gernhard's actual time density; no beta/quantile routine is used."""
    coefficient = k * comb(n, k)
    if birth == death:
        return (coefficient * birth ** (n - k + 1) * t ** (n - k)
                / (1 + birth * t) ** (n + 1))
    r = birth - death
    e = mp.exp(-r * t)
    one_minus_e = -mp.expm1(-r * t)
    denominator = r + death * one_minus_e
    return (coefficient * birth ** (n - k + 1) * r ** (k + 1)
            * e ** k * one_minus_e ** (n - k) / denominator ** (n + 1))


def quantile(birth, death, u):
    if u == 1:
        return mp.inf
    if birth == death:
        return u / (birth * (1 - u))
    r = birth - death
    # log1p is algebraically equivalent to the Lean definition and stays stable
    # as death approaches birth.
    return mp.log1p(r * u / (birth * (1 - u))) / r


def cdf_and_derivative(birth, death, t):
    if birth == death:
        return birth * t / (1 + birth * t), birth / (1 + birth * t) ** 2
    r = birth - death
    z = -mp.expm1(-r * t)
    den = r + death * z
    return birth * z / den, birth * r ** 2 * mp.exp(-r * t) / den ** 2


def kernel(birth, death, s, u):
    """Explicit supercritical power / critical exponential kernel."""
    if s == 0:
        return mp.mpf(1)
    if u == 1:
        return mp.mpf(0)
    if birth == death:
        return mp.exp(-s * u / (birth * (1 - u)))
    q = death / birth
    return mp.power((1 - u) / (1 - q * u), s / (birth - death))


def beta_pdf(n, k, u):
    return u ** (n - k) * (1 - u) ** (k - 1) / mp.beta(n - k + 1, k)


def time_integral(n, birth, death, s):
    def density(t):
        return mp.fsum(real(rank_weight(n, k)) * rank_density(n, k, birth, death, t)
                       for k in range(2, n + 1))
    # Scale by birth only, independently of the CDF used in the beta method.
    return mp.quad(lambda z: mp.exp(-s * z / birth) * density(z / birth) / birth,
                   [0, 1, 3, 10, mp.inf])


def beta_integral(n, birth, death, s):
    return mp.fsum(real(rank_weight(n, k)) * mp.quad(
        lambda u: beta_pdf(n, k, u) * kernel(birth, death, s, u),
        [0, mp.mpf('0.25'), mp.mpf('0.5'), mp.mpf('0.75'), 1])
        for k in range(2, n + 1))


def hypergeometric_formula(n, birth, death, s):
    a, q = s / (birth - death), death / birth
    return mp.fsum(real(rank_weight(n, k))
        * mp.beta(n - k + 1, k + a) / mp.beta(n - k + 1, k)
        * mp.hyp2f1(a, n - k + 1, n + 1 + a, q)
        for k in range(2, n + 1))


def asd_from_laplace(laplace, population, s):
    return mp.mpf(3) / 4 * (1 - laplace / (1 + population * s))


def heled_n3(population, mutation, birth):
    """Published expanded Eq. (10), transcribed independently."""
    numerator = 6 * mutation * (32 * mutation ** 2 * population
        + 60 * birth * mutation * population + 27 * birth ** 2 * population
        + 12 * mutation + 18 * birth)
    denominator = ((4 * mutation + 3 * birth) * (8 * mutation + 9 * birth)
                   * (8 * mutation * population + 3))
    return numerator / denominator


def heled_general(n, population, s, birth):
    """Published Eq. (9); avoid its removable singularity at s/birth = 1."""
    w = s / birth
    within = mp.mpf(3) / 4 * population * s / (1 + population * s)
    correction = (mp.mpf(3) * (n + 1)
        / (4 * (n - 1) * (w - 1) * (w * birth * population + 1)))
    return within + correction * ((w + 1) / mp.binomial(w + n, n)
                                  + w * (n - 1) / (n + 1) - 1)


def beta_cdf_fraction(n: int, k: int, u: Fraction) -> Fraction:
    # Exact integer-beta CDF: P[Binomial(n,u) >= n-k+1].
    return sum((comb(n, j) * u ** j * (1 - u) ** (n - j)
                for j in range(n - k + 1, n + 1)), Fraction(0))


def beta_primitive_fraction(p: int, q: int, u: Fraction) -> Fraction:
    """The finite antiderivative betaPrimitive in BetaGridDefs.lean."""
    return sum(((-1) ** j * comb(q, j) * u ** (p + j + 1) / (p + j + 1)
                for j in range(q + 1)), Fraction(0))


def beta_cell_fraction(n: int, k: int, a: Fraction, b: Fraction) -> Fraction:
    """The exact factorial/polynomial expression betaCellMassFormula."""
    p, q = n - k, k - 1
    normalizer = Fraction(factorial(p) * factorial(q), factorial(p + q + 1))
    return (beta_primitive_fraction(p, q, b)
            - beta_primitive_fraction(p, q, a)) / normalizer


def grid_bracket(n, birth, death, s, cells=64):
    """Exact rational cell masses; high-precision (not interval) endpoints."""
    components = [(rank_weight(n, k),
                   [beta_cell_fraction(n, k, Fraction(0), Fraction(i, cells))
                    for i in range(cells + 1)])
                  for k in range(2, n + 1)]
    mixture_cdf = [sum((w * cdf[i] for w, cdf in components), Fraction(0))
                   for i in range(cells + 1)]
    weighted_max = sum((w * max(cdf[i + 1] - cdf[i] for i in range(cells))
                        for w, cdf in components), Fraction(0))
    masses = [mixture_cdf[i + 1] - mixture_cdf[i] for i in range(cells)]
    assert min(masses) >= 0 and sum(masses) == 1
    values = [kernel(birth, death, s, mp.mpf(i) / cells) for i in range(cells + 1)]
    lower = mp.fsum(real(p) * values[i + 1] for i, p in enumerate(masses))
    upper = mp.fsum(real(p) * values[i] for i, p in enumerate(masses))
    return lower, upper, max(masses), weighted_max


def run(dps=70):
    mp.mp.dps = dps
    tolerance = mp.power(10, -(dps - 25))
    comparisons, errors = 0, []

    def close(label, actual, expected):
        nonlocal comparisons
        error = abs(actual - expected)
        errors.append(error)
        comparisons += 1
        if error > tolerance * max(1, abs(expected)):
            raise AssertionError(f'{label}: error {mp.nstr(error, 12)} > tolerance')

    # Exact rational survival and normalization, separate from Lean evaluation.
    for n in range(2, 31):
        assert sum(rank_weight(n, k) for k in range(2, n + 1)) == 1
        for k in range(2, n + 1):
            survival = Fraction(1)
            for j in range(k + 1, n + 1):
                survival *= 1 - Fraction(2, j * (j - 1))
            assert survival * Fraction(2, k * (k - 1)) == rank_weight(n, k)

    # Independently compare the finite antiderivative with the binomial CDF,
    # then with mpmath's incomplete beta.
    for n in (2, 3, 5, 12):
        for k in range(2, n + 1):
            for u in (Fraction(1, 5), Fraction(7, 10)):
                mass = beta_cell_fraction(n, k, Fraction(0), u)
                assert mass == beta_cdf_fraction(n, k, u)
                close('integer-beta CDF', real(mass),
                      mp.betainc(n - k + 1, k, 0, real(u), regularized=True))

    # n, birth, death, mean coalescent population parameter, JC Laplace rate.
    cases = [(2, '1', '0', '0.7', '0.4'), (3, '1.3', '0', '0.4', '0.8'),
        (3, '0.7', '0.2', '2.0', '0.3'), (4, '2', '1.2', '0.05', '2.3'),
        (7, '1.1', '0.9', '3', '0.07'), (12, '0.8', '0.3', '0.8', '1.7'),
        (2, '1', '1', '0.7', '0.4'), (5, '0.8', '0.8', '1.4', '0.6'),
        (4, '1', '0.999999', '0.3', '0.8'), (3, '1.2', '0.7', '0.4', '0')]
    records = []
    for number, (n, bs, ds, ns, ss) in enumerate(cases, 1):
        birth, death, population, s = map(mp.mpf, (bs, ds, ns, ss))
        direct = time_integral(n, birth, death, s)
        beta = beta_integral(n, birth, death, s)
        close(f'case {number} time vs beta', direct, beta)
        close(f'case {number} time-density mass', time_integral(n, birth, death, 0), 1)
        for k in range(2, n + 1):
            for us in ('0.001', '0.2', '0.7', '0.97'):
                u = mp.mpf(us)
                t = quantile(birth, death, u)
                cdf, derivative = cdf_and_derivative(birth, death, t)
                close('CDF inverse', cdf, u)
                close('density substitution', rank_density(n, k, birth, death, t),
                      beta_pdf(n, k, u) * derivative)
                close('explicit kernel', kernel(birth, death, s, u), mp.exp(-s * t))
        if death < birth and death / birth < mp.mpf('0.99'):
            close('Euler vs hypergeometric', beta,
                  hypergeometric_formula(n, birth, death, s))
        asd = asd_from_laplace(beta, population, s)
        assert 0 <= asd <= mp.mpf(3) / 4
        lower, upper, max_mass, weighted_max = grid_bracket(n, birth, death, s)
        assert lower - tolerance <= beta <= upper + tolerance
        assert upper - lower <= real(max_mass) + tolerance
        assert max_mass <= weighted_max <= Fraction(n, 64)
        explicit_asd_rate = Fraction(3 * n, 4 * 64) / (1 + Fraction(ns) * Fraction(ss))
        asd_grid_width = mp.mpf(3) / 4 * (upper - lower) / (1 + population * s)
        assert asd_grid_width <= real(explicit_asd_rate) + tolerance
        records.append(dict(n=n, birth=bs, death=ds, N=ns, s=ss,
            laplace=mp.nstr(beta, 35), asd=mp.nstr(asd, 35),
            direct_beta_error=mp.nstr(abs(direct - beta), 8),
            grid64_width=mp.nstr(upper - lower, 12), max_bin_mass=str(max_mass),
            formal_grid_bound=str(weighted_max),
            explicit_asd_rate=str(explicit_asd_rate),
            asd_grid_bound=mp.nstr(mp.mpf(3)/4*real(weighted_max)/(1+population*s), 12)))
        print(f'case {number:2d}: n={n:2d}, death/birth={mp.nstr(death/birth, 8)}, '
              f'ASD={mp.nstr(asd, 18)}', flush=True)

    # The MSC waiting integral is checked directly, independently of its Laplace factor.
    for population, s, divergence in [(mp.mpf('.4'), mp.mpf('.8'), mp.mpf('0')),
            (mp.mpf('2'), mp.mpf('.03'), mp.mpf('3.1')),
            (mp.mpf('.07'), mp.mpf('4.5'), mp.mpf('.8'))]:
        conditional = mp.quad(lambda t: mp.exp(-t / population) / population
            * mp.mpf(3) / 4 * (-mp.expm1(-s * (divergence + t))), [0, mp.inf])
        close('MSC waiting integral', conditional,
              mp.mpf(3) / 4 * (1 - mp.exp(-s * divergence) / (1 + s * population)))

    for birth, population, s in [(mp.mpf('1.3'), mp.mpf('.4'), mp.mpf('.8')),
            (mp.mpf('1'), mp.mpf('2'), mp.mpf('1')),
            (mp.mpf('.08'), mp.mpf('7'), mp.mpf('3.7'))]:
        laplace3 = beta_integral(3, birth, 0, s)
        close('Heled n=3 Eq10', asd_from_laplace(laplace3, population, s),
              heled_n3(population, 3 * s / 8, birth))
        close('n=3 rational transform', laplace3,
              birth * (s + 6 * birth) / ((s + 2 * birth) * (s + 3 * birth)))
        for n in (2, 4, 9):
            if s != birth:
                close('Heled general Eq9',
                      asd_from_laplace(beta_integral(n, birth, 0, s), population, s),
                      heled_general(n, population, s, birth))

    # n=2 checks include zero mutation, the Yule exponential age law, a direct
    # gene-age convolution at its equal-rate Erlang limit, and critical E3.
    for birth, s in [(mp.mpf('1'), mp.mpf('0')), (mp.mpf('.7'), mp.mpf('.3')),
                     (mp.mpf('2'), mp.mpf('4'))]:
        close('n=2 Yule', beta_integral(2, birth, 0, s), 2 * birth / (2 * birth + s))
        c = s / birth
        close('n=2 critical E3', beta_integral(2, birth, birth, s),
              2 * mp.exp(c) * mp.expint(3, c))
    birth, population, s = mp.mpf('2'), mp.mpf('.25'), mp.mpf('1.7')
    rate = 2 * birth
    gene_asd = mp.quad(lambda t: rate ** 2 * t * mp.exp(-rate * t)
        * mp.mpf(3) / 4 * (-mp.expm1(-s * t)), [0, mp.inf])
    close('n=2 equal-rate gene convolution', gene_asd,
          asd_from_laplace(rate / (rate + s), population, s))

    # Critical continuity is a finite numerical comparison, not a proof of a limit.
    critical = beta_integral(4, mp.mpf(1), mp.mpf(1), mp.mpf('.8'))
    near = beta_integral(4, mp.mpf(1), mp.mpf('0.999999999999'), mp.mpf('.8'))
    assert 0 <= near - critical < mp.mpf('1e-10')
    return dict(status='PASS', precision_dps=dps, tolerance=mp.nstr(tolerance, 8),
        comparisons=comparisons, max_comparison_error=mp.nstr(max(errors), 12),
        exact_rank_cases='all 2 <= k <= n <= 30',
        near_critical_difference=mp.nstr(near - critical, 12), cases=records,
        explicit_rate_cases=len(cases),
        qualification='High-precision numerical audit; not interval arithmetic or a formal proof.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dps', type=int, default=70)
    parser.add_argument('--json', type=Path, help='optional machine-readable output')
    args = parser.parse_args()
    if args.dps < 60:
        parser.error('--dps must be at least 60')
    report = run(args.dps)
    if args.json:
        args.json.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'cases'}, indent=2))
