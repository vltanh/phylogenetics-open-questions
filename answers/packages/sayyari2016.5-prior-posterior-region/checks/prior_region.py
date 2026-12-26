#!/usr/bin/env python3
"""Constructive prior-sensitivity calculator for the local MSC likelihood.

Floating-point prototype, not extracted verified code. The mathematical theorem
applies to exact real inputs; this implementation reports its replay error.
"""
from __future__ import annotations

import argparse
import json
import math


def _logsumexp(xs):
    m = max(xs)
    return m + math.log(sum(math.exp(x - m) for x in xs))


def posterior_from_prior(counts, atoms, masses):
    """Independently evaluate the actual MSC probabilities and Bayes evidences."""
    logs = []
    n = sum(counts)
    for c in counts:
        terms = []
        for t, mass in zip(atoms, masses):
            if mass == 0:
                continue
            q = math.exp(-t) / 3
            p = 1 - 2 * q
            terms.append(math.log(mass) + c * math.log(p) + (n-c) * math.log(q))
        logs.append(_logsumexp(terms))
    total = _logsumexp(logs)
    return [math.exp(x-total) for x in logs]


def witness(counts, target, lower=0.0, upper=None):
    if len(counts) != 3 or not all(math.isfinite(c) and c >= 0 for c in counts):
        raise ValueError("counts must be three finite nonnegative numbers")
    if not counts[0] > counts[1] > counts[2]:
        raise ValueError("the inverse calculator requires strictly decreasing counts")
    if len(target) != 3 or min(target) <= 0 or abs(sum(target)-1) > 1e-10:
        raise ValueError("target must be a positive probability triple summing to one")
    if lower < 0 or (upper is not None and upper <= lower):
        raise ValueError("require 0 <= lower < upper, or omit upper")
    a, b = counts[0]-counts[2], counts[1]-counts[2]
    alpha = a/b
    ell = (3*math.exp(lower)-2)**b
    x, y = target[1]/target[2], target[0]/target[2]
    phi = lambda z: z**alpha
    tolerance = 1e-10 * max(1, x, y)
    if x < ell-tolerance or y < phi(x)-tolerance:
        raise ValueError("target is outside the attainable posterior region")
    if abs(x-ell) <= tolerance:
        if abs(y-phi(ell)) > tolerance:
            raise ValueError("the lower-endpoint mean permits only a point prior")
        atoms, masses = [lower], [1.0]
    else:
        def chord_at(t):
            return phi(ell)+(x-ell)*(phi(t)-phi(ell))/(t-ell)
        if upper is None:
            hi = max(x, ell+1)
            while chord_at(hi) < y:
                hi = ell + 2*(hi-ell)
                if not math.isfinite(hi) or not math.isfinite(chord_at(hi)):
                    raise ValueError("floating point range exceeded; rescale counts or use exact arithmetic")
        else:
            hi = (3*math.exp(upper)-2)**b
            if x > hi+tolerance or y > chord_at(hi)+tolerance:
                raise ValueError("target is outside the bounded-prior region")
        lo = x
        for _ in range(150):
            mid = (lo+hi)/2
            if chord_at(mid) < y:
                lo = mid
            else:
                hi = mid
        tcoord = (lo+hi)/2
        weight = min(1.0, max(0.0, (x-ell)/(tcoord-ell)))
        r0, r1 = ell**(1/b), tcoord**(1/b)
        atoms = [math.log((r0+2)/3), math.log((r1+2)/3)]
        n, c = sum(counts), counts[2]
        logh = [c*math.log(r)-n*math.log(r+2) for r in (r0, r1)]
        unnormalized = [math.log(w)-h if w else -math.inf
                        for w, h in zip((1-weight, weight), logh)]
        logtotal = _logsumexp(unnormalized)
        masses = [math.exp(q-logtotal) for q in unnormalized]
    replay = posterior_from_prior(counts, atoms, masses)
    return {"counts": counts, "target": target, "alpha": alpha,
            "moment_coordinates": {"x": x, "y": y},
            "branch_lengths": atoms, "prior_masses": masses,
            "replayed_posterior": replay,
            "max_absolute_replay_error": max(abs(p-q) for p,q in zip(target,replay))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--counts", nargs=3, type=float, required=True)
    parser.add_argument("--target", nargs=3, type=float, required=True)
    parser.add_argument("--lower", type=float, default=0.0)
    parser.add_argument("--upper", type=float)
    args = parser.parse_args()
    try:
        print(json.dumps(witness(args.counts, args.target, args.lower, args.upper), indent=2))
    except (ValueError, OverflowError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
