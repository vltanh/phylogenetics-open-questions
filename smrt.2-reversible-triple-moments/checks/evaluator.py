#!/usr/bin/env python3
"""Exact analytic MSC triple formula evaluated in floating-point arithmetic.

No numerical genealogy integration is used by `site_probabilities`.
SciPy/NumPy floating-point error is not interval-certified.
States use arbitrary irreducible reversible finite-state generators;
all population generators must be scalar multiples of the same Q.
"""

from dataclasses import dataclass
from itertools import product
import argparse
import json
import numpy as np


@dataclass(frozen=True)
class Parameters:
    coal_internal: float = 1.0
    coal_root: float = 1.0
    internode: float = 0.5
    rate_internal: float = 1.0
    rate_root: float = 1.0
    terminal_A: float = 0.2
    terminal_B: float = 0.2
    terminal_C: float = 0.7

    def validate(self):
        v = np.array(list(self.__dict__.values()))
        if not np.isfinite(v).all():
            raise ValueError("All parameters must be finite")
        if self.coal_internal <= 0 or self.coal_root <= 0:
            raise ValueError("Both coalescence rates must be positive")
        if np.any(v[2:] < 0):
            raise ValueError("Times, exposures, and mutation multipliers must be nonnegative")


def reversible_generator(pi, exchangeabilities):
    """Construct Q_ij=s_ij*pi_j, with no arbitrary rate normalization."""
    pi = np.asarray(pi, dtype=float)
    s = np.asarray(exchangeabilities, dtype=float)
    if pi.ndim != 1 or len(pi) < 2 or s.shape != (len(pi), len(pi)):
        raise ValueError("Require >=2 states and a matching square exchangeability matrix")
    if not np.isfinite(pi).all() or not np.isfinite(s).all():
        raise ValueError("Inputs must be finite")
    if np.any(pi <= 0) or not np.isclose(pi.sum(), 1):
        raise ValueError("Stationary frequencies must be positive and sum to one")
    if not np.allclose(s, s.T) or np.any(s < 0):
        raise ValueError("Exchangeabilities must be nonnegative and symmetric")
    q = s * pi[None, :]
    np.fill_diagonal(q, 0)
    np.fill_diagonal(q, -q.sum(axis=1))
    return q


def reversible_spectrum(q, pi):
    q = np.asarray(q, dtype=float)
    pi = np.asarray(pi, dtype=float)
    n = len(pi)
    if q.shape != (n, n) or n < 2 or np.any(pi <= 0) or not np.isclose(pi.sum(), 1):
        raise ValueError("Invalid generator shape or stationary distribution")
    if not np.isfinite(q).all() or not np.isfinite(pi).all():
        raise ValueError("Generator and frequencies must be finite")
    off = q.copy()
    np.fill_diagonal(off, 0)
    if np.min(off) < -1e-12 or not np.allclose(q.sum(axis=1), 0, atol=1e-10):
        raise ValueError("Q must be a continuous-time Markov generator")
    sym = np.sqrt(pi)[:, None] * q / np.sqrt(pi)[None, :]
    if not np.allclose(sym, sym.T, rtol=1e-10, atol=1e-12):
        raise ValueError("Q is not reversible with the supplied frequencies")
    values, vectors = np.linalg.eigh((sym + sym.T) / 2)
    order = np.argsort(values)[::-1]
    values, vectors = values[order], vectors[:, order]
    if values[0] > 1e-9 or abs(values[0]) > 1e-9:
        raise ValueError("No zero stationary eigenvalue detected")
    if values[1] >= -1e-12:
        raise ValueError("This evaluator requires an irreducible generator")
    decay = np.maximum(-values, 0)
    decay[0] = 0.0
    phi = vectors / np.sqrt(pi)[:, None]
    if np.dot(pi, phi[:, 0]) < 0:
        phi[:, 0] *= -1
    phi[:, 0] = 1.0
    return decay, phi


def decay_bridge(u, v, h):
    """Stable (exp(-v*h)-exp(-u*h))/(u-v), with exact resonance branch.

    For physical u,v,h>=0 this uses only decaying exponentials; a negative
    difference never produces a growing exponential that subsequently cancels.
    """
    u, v = np.broadcast_arrays(np.asarray(u, dtype=float), np.asarray(v, dtype=float))
    gap = np.abs(u-v)
    ratio = np.full(gap.shape, h, dtype=float)
    np.divide(-np.expm1(-gap*h), gap, out=ratio, where=(gap != 0))
    return np.exp(-np.minimum(u, v)*h) * ratio


def moment_tensor(decay, phi, pi, p):
    p.validate()
    x, y, z = decay[:, None, None], decay[None, :, None], decay[None, None, :]
    a, b, h, r, t = p.coal_internal, p.coal_root, p.internode, p.rate_internal, p.rate_root
    response = b/(b+2*t*decay)
    ri, rj, rk = response[:, None, None], response[None, :, None], response[None, None, :]
    coeff = np.einsum("a,ai,aj,ak->ijk", pi, phi, phi, phi, optimize=True)
    early = a*rk*decay_bridge(a+r*(x+y), r*z, h)
    late = np.exp(-(a+r*(x+y))*h) * b/(3*b+t*(x+y+z)) * (ri+rj+rk)
    terminal = np.exp(-(p.terminal_A*x + p.terminal_B*y + p.terminal_C*z))
    return coeff*terminal*(early+late)


def site_probabilities(q, pi, parameters=Parameters()):
    """Return the q×q×q site-pattern tensor in A,B,C order."""
    pi = np.asarray(pi, dtype=float)
    decay, phi = reversible_spectrum(q, pi)
    moments = moment_tensor(decay, phi, pi, parameters)
    result = np.einsum("ai,bj,ck,ijk->abc", phi, phi, phi, moments, optimize=True)
    return result * pi[:, None, None]*pi[None, :, None]*pi[None, None, :]


def rate_mixture(q, pi, parameters, rates, weights):
    """Common-across-populations finite site-rate mixture, normalized weights."""
    rates, weights = np.asarray(rates, float), np.asarray(weights, float)
    if rates.ndim != 1 or rates.size == 0 or rates.shape != weights.shape:
        raise ValueError("Rates and weights must be nonempty equally sized vectors")
    if not np.isfinite(rates).all() or not np.isfinite(weights).all():
        raise ValueError("Rates and weights must be finite")
    if np.any(rates < 0) or np.any(weights < 0) or not np.isclose(weights.sum(), 1):
        raise ValueError("Require nonnegative rates and normalized nonnegative weights")
    from dataclasses import replace
    out = np.zeros((len(pi),)*3)
    for rate, weight in zip(rates, weights):
        p = replace(parameters,
                    rate_internal=parameters.rate_internal*rate,
                    rate_root=parameters.rate_root*rate,
                    terminal_A=parameters.terminal_A*rate,
                    terminal_B=parameters.terminal_B*rate,
                    terminal_C=parameters.terminal_C*rate)
        out += weight*site_probabilities(q, pi, p)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", help="Write a JSON tensor to this filename")
    args = parser.parse_args()
    pi = np.array([0.3, 0.2, 0.25, 0.25])
    s = np.array([[0, 1, 3, 2], [1, 0, 2, 4], [3, 2, 0, 1], [2, 4, 1, 0]], dtype=float)
    q = reversible_generator(pi, s)
    p = Parameters(coal_internal=1.2, coal_root=0.8, internode=0.4,
                   rate_internal=0.6, rate_root=0.5,
                   terminal_A=0.1, terminal_B=0.2, terminal_C=0.3)
    result = site_probabilities(q, pi, p)
    payload = dict(parameters=p.__dict__, frequencies=pi.tolist(), generator=q.tolist(),
                   state_order=["A", "C", "G", "T"], tensor=result.tolist(),
                   mass=float(result.sum()), minimum=float(result.min()))
    text = json.dumps(payload, indent=2)
    if args.output:
        from pathlib import Path
        Path(args.output).write_text(text+"\n")
    else:
        print(text)


if __name__ == "__main__":
    main()
