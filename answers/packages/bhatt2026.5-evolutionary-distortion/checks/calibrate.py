#!/usr/bin/env python3
"""Deterministic calibration from positive estimated eigenmode correlations.

The input must provide a common physical tree diameter H and lower pair distance L.
This program does not estimate a substitution model or infer that calibration.
All calculations use Python Decimal; the proof is in the manuscript/Lean draft.
Numbers are rounded approximations, not certified outward interval enclosures.
"""
from decimal import Decimal, localcontext
import json
import sys

D = Decimal


def calculate(data):
    with localcontext() as ctx:
        ctx.prec = 70
        lower, height = D(str(data['L'])), D(str(data['H']))
        delta = D(str(data.get('relative_error', '0')))
        if not (0 <= lower < height and 0 <= delta < 1):
            raise ValueError('Require 0 <= L < H and 0 <= relative_error < 1.')
        p = [D(str(x)) for x in data['p']]
        q = [D(str(x)) for x in data['q']]
        if not p or len(p) != len(q) or min(p + q) <= 0:
            raise ValueError('p and q must have the same positive length and positive entries.')
        model = data.get('model', 'finite')
        if model == 'finite':
            weights = [D(str(x)) for x in data['weights']]
            rates = [D(str(x)) for x in data['rates']]
            if not weights or len(weights) != len(rates) or min(weights) <= 0:
                raise ValueError('Every supported rate category needs a positive weight.')
            if min(rates) < 0 or sum(weights) != 1:
                raise ValueError('Require nonnegative rates and weights summing exactly to one.')

            def effective(t):
                # Cancel the common exp(-min_rate*t) before evaluation.  At least
                # one positive term then survives even at large branch lengths.
                min_rate = min(rates)
                terms = [w * (-(r - min_rate) * t).exp()
                         for w, r in zip(weights, rates)]
                return sum(r * x for r, x in zip(rates, terms)) / sum(terms)

            a, b = effective(height), effective(lower)
            uniform_lower = min(rates)
        elif model == 'gamma':
            alpha = D(str(data['alpha']))
            if alpha <= 0:
                raise ValueError('Gamma shape alpha must be positive.')
            a, b = alpha / (alpha + height), alpha / (alpha + lower)
            uniform_lower = D(0)
        else:
            raise ValueError('model must be finite or gamma.')
        contrasts = [x.ln() - y.ln() for x, y in zip(p, q)]
        observed = max(contrasts) - min(contrasts)
        error = 2 * ((1 + delta).ln() - (1 - delta).ln())
        lo = max(D(0), (observed - error) / b) if b else D(0)
        hi = (observed + error) / a if a else None
        return {
            'model': model,
            'numerics': '70-digit rounded Decimal approximations; interval endpoints are not certified outward enclosures.',
            'assumption': 'Both underlying path-distance vectors have the same physical diameter H and all entries in [L,H].',
            'hilbert_observed': str(observed),
            'hilbert_error_bound': str(error),
            'optimal_lower_constant': str(a),
            'optimal_upper_constant': str(b),
            'uniform_lower_over_all_diameters': str(uniform_lower),
            'tropical_distance_interval': [str(lo), None if hi is None else str(hi)],
        }


if __name__ == '__main__':
    with open(sys.argv[1]) if len(sys.argv) > 1 else sys.stdin as stream:
        result = calculate(json.load(stream))
    print(json.dumps(result, indent=2))
