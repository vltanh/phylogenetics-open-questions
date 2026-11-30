#!/usr/bin/env python3
"""Independent checks of the analytic triple-spectrum evaluator.

The principal reference computation integrates ordinary finite-state
Felsenstein gene-tree likelihoods, computed with scipy.linalg.expm. It neither
uses eigenvectors nor the closed spectral expression. Gaussian quadrature is
numerical evidence, not a certified probability proof.
"""

from dataclasses import replace
from functools import lru_cache
from pathlib import Path
import json
import math
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import expm
from scipy.special import roots_laguerre
from evaluator import (Parameters, reversible_generator, reversible_spectrum,
                       site_probabilities, moment_tensor, decay_bridge, rate_mixture)


def integrate_gene_histories(q, pi, p, order=32):
    """Integrate the actual four gene-history families without spectral formulas."""
    a, b, h, r, t = p.coal_internal, p.coal_root, p.internode, p.rate_internal, p.rate_root
    x, wx = roots_laguerre(order)
    nodes, weights = leggauss(order)
    internal_times, internal_weights = (nodes+1)*h/2, weights*h/2
    result = np.zeros((len(pi),)*3)

    @lru_cache(maxsize=None)
    def transition(exposure):
        return expm(q*exposure)

    def gene(pa, pb, pc, inner):
        aa, bb, cc, kk = map(transition, (float(pa), float(pb), float(pc), float(inner)))
        root_to_cherry_and_c = kk.T @ (pi[:, None]*cc)
        return np.einsum("va,vb,vc->abc", aa, bb, root_to_cherry_and_c, optimize=True)

    for u, wu in zip(internal_times, internal_weights):
        for v, wv in zip(x, wx):
            w = v/b
            result += wu*a*math.exp(-a*u)*wv*gene(
                p.terminal_A+r*u, p.terminal_B+r*u,
                p.terminal_C+t*w, r*(h-u)+t*w)

    ea, eb, ec = p.terminal_A+r*h, p.terminal_B+r*h, p.terminal_C
    survival = math.exp(-a*h)
    for v, wv in zip(x, wx):
        u = v/(3*b)
        for z, wz in zip(x, wx):
            w = z/b
            weight = survival*wv*wz/3
            ab_c = gene(ea+t*u, eb+t*u, ec+t*(u+w), t*w)
            ac_b = gene(ea+t*u, ec+t*u, eb+t*(u+w), t*w).transpose(0, 2, 1)
            bc_a = gene(eb+t*u, ec+t*u, ea+t*(u+w), t*w).transpose(2, 0, 1)
            result += weight*(ab_c+ac_b+bc_a)
    return result


def sanity(q, pi, p):
    probs = site_probabilities(q, pi, p)
    assert np.isfinite(probs).all()
    assert probs.min() >= -2e-13
    assert abs(probs.sum()-1) < 2e-12
    for axes in [(0, 1), (0, 2), (1, 2)]:
        assert np.max(np.abs(probs.sum(axis=axes)-pi)) < 2e-12
    swapped = site_probabilities(q, pi, replace(p, terminal_A=p.terminal_B, terminal_B=p.terminal_A))
    assert np.max(np.abs(probs-swapped.transpose(1, 0, 2))) < 2e-12
    decay, phi = reversible_spectrum(q, pi)
    moments = moment_tensor(decay, phi, pi, p)
    recovered = np.einsum("abc,ai,bj,ck->ijk", probs, phi, phi, phi, optimize=True)
    assert np.max(np.abs(recovered-moments)) < 5e-12
    return probs


def main():
    rng = np.random.default_rng(20261129)
    cases = []
    pi = np.array([0.5, 0.5])
    q = np.array([[-0.6, 0.6], [0.6, -0.6]])
    cases.append(("CFN", q, pi, Parameters(rate_root=0.3)))
    pi = np.ones(4)/4
    q = reversible_generator(pi, np.ones((4, 4)))
    cases.append(("JC_repeated_eigenvalues", q, pi, Parameters(coal_root=1.4, rate_root=0.4)))
    pi = np.array([0.3, 0.2, 0.25, 0.25])
    s = np.array([[0, 1, 3, 2], [1, 0, 2, 4], [3, 2, 0, 1], [2, 4, 1, 0]], float)
    q = reversible_generator(pi, s)
    p = Parameters(coal_internal=1.2, coal_root=0.8, internode=0.4,
                   rate_internal=0.6, rate_root=0.3,
                   terminal_A=0.1, terminal_B=0.2, terminal_C=0.3)
    cases.append(("GTR_relaxed_clock", q, pi, p))
    q3 = np.array([[-1, 1, 0], [1, -2, 1], [0, 1, -1]], float)
    pi3 = np.ones(3)/3
    cases.append(("three_state_resonance", q3, pi3,
                  Parameters(coal_internal=1, coal_root=1, internode=0.7,
                             rate_internal=1, rate_root=0.2)))
    reports = []
    for name, q, pi, p in cases:
        actual = sanity(q, pi, p)
        reference = integrate_gene_histories(q, pi, p, 32)
        error = float(np.max(np.abs(actual-reference)))
        assert error < 3e-10, (name, error)
        reports.append(dict(case=name, states=len(pi), patterns=int(actual.size),
                            max_quadrature_error=error, mass=float(actual.sum())))

    # A negative spectral difference can actually occur with nonzero coefficient.
    lam, phi = reversible_spectrum(q3, pi3)
    coeff = np.einsum("a,ai,aj,ak->ijk", pi3, phi, phi, phi)
    assert np.allclose(lam, [0, 1, 3])
    assert abs(coeff[1, 1, 2]) > 0.1
    assert 0.2+lam[1]+lam[1]-lam[2] < 0
    negative_case = replace(cases[-1][3], coal_internal=0.2)
    negative_probs = sanity(q3, pi3, negative_case)
    negative_ref = integrate_gene_histories(q3, pi3, negative_case, 32)
    error = float(np.max(np.abs(negative_probs-negative_ref)))
    assert error < 3e-10
    reports.append(dict(case="negative_spectral_difference", states=3, patterns=27,
                        max_quadrature_error=error))

    # Boundary branches, zero mutation, and very long internodes.
    boundary_count = 0
    for h in [0, 1e-12, 0.4, 1000]:
        for root in [0, 0.2]:
            sanity(q3, pi3, replace(negative_case, internode=h, rate_root=root))
            boundary_count += 1
    all_zero = Parameters(rate_internal=0, rate_root=0,
                          terminal_A=0, terminal_B=0, terminal_C=0)
    diagonal = site_probabilities(q3, pi3, all_zero)
    expected = np.zeros_like(diagonal)
    for i in range(3):
        expected[i, i, i] = pi3[i]
    assert np.max(np.abs(diagonal-expected)) < 2e-12

    # Resonance branch and symmetry, including adjacent floating-point values.
    for u in [0, 0.01, 1, 1000]:
        for h in [0, 0.3, 1000]:
            assert np.isclose(decay_bridge(u, u, h), h*np.exp(-u*h), atol=0, rtol=1e-14)
            for v in [np.nextafter(u, np.inf), u+1e-8, u+0.1]:
                assert np.isfinite(decay_bridge(u, v, h))
                assert decay_bridge(u, v, h) >= 0
                assert decay_bridge(u, v, h) == decay_bridge(v, u, h)

    random_count = 0
    for n in [3, 4, 5, 8, 20]:
        pi = rng.dirichlet(np.ones(n)*2)
        s = rng.uniform(0.1, 2, (n, n))
        s = (s+s.T)/2
        q = reversible_generator(pi, s)
        p = Parameters(coal_internal=0.4, coal_root=1.3, internode=0.6,
                       rate_internal=0.5, rate_root=0.2,
                       terminal_A=0.3, terminal_B=0.2, terminal_C=0.8)
        sanity(q, pi, p)
        random_count += 1
    # A finite category mixture, including the invariant category.
    mixed = rate_mixture(q, pi, p, [0, 0.2, 1, 2], [0.1, 0.2, 0.4, 0.3])
    assert abs(mixed.sum()-1) < 2e-12 and mixed.min() > -2e-13
    report = dict(status="passed", quadrature=reports,
                  boundary_cases=boundary_count, additional_state_counts=[3, 4, 5, 8, 20],
                  random_generators=random_count, mixture_categories=4,
                  verification="Numerical cross-check; no Lean compilation or certified error bound")
    out = Path(__file__).resolve().parent/"results.json"
    out.write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
