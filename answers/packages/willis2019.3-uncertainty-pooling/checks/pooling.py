#!/usr/bin/env python3
"""Exact real-arithmetic pooling bounds and finite extremizers for a spider.

SymPy keeps rational examples and square-root endpoints exact. The O(studies +
pages) claim counts arithmetic operations; it is not a bit-complexity claim.
"""
from dataclasses import dataclass
import json
import sympy as sp


def exact(x):
    return sp.sympify(x)


def nonnegative(x):
    answer = sp.simplify(x).is_nonnegative
    if answer is None:
        raise ValueError(f"Cannot certify the sign of {x}")
    return bool(answer)


def positive(x):
    return nonnegative(x) and sp.simplify(x) != 0


@dataclass(frozen=True)
class Study:
    ray: int
    radius: object
    variance: object


@dataclass(frozen=True)
class Atom:
    weight: object
    ray: int
    radius: object


def identified_interval(studies, weights, pages):
    """Return all upper/lower scores, selected ray, and exact radial interval."""
    if pages < 3:
        raise ValueError("The sharp interval requires at least three pages")
    if len(studies) != len(weights):
        raise ValueError("One fixed weight is required for each study")
    weights = list(map(exact, weights))
    if any(not nonnegative(w) for w in weights) or sp.simplify(sum(weights)-1) != 0:
        raise ValueError("Weights must be nonnegative and sum to one")
    by_ray = [sp.Integer(0)] * pages
    corrected = [sp.Integer(0)] * pages
    total_radius = total_root = sp.Integer(0)
    for s, w in zip(studies, weights):
        r, v = exact(s.radius), exact(s.variance)
        if not 0 <= s.ray < pages or not nonnegative(r) or not nonnegative(v):
            raise ValueError("Invalid study summary")
        root = sp.sqrt(r*r+v)
        total_radius += w*r
        total_root += w*root
        if positive(r):
            by_ray[s.ray] += w*r
            corrected[s.ray] += w*(r+root)
    upper = [sp.simplify(2*a-total_radius) for a in by_ray]
    lower = [sp.simplify(c-total_root) for c in corrected]
    winners = [j for j, u in enumerate(upper) if positive(u)]
    assert len(winners) <= 1
    if not winners:
        return dict(ray=None, lower=lower, upper=upper, interval=(sp.Integer(0), sp.Integer(0)))
    j = winners[0]
    lo = lower[j] if nonnegative(lower[j]) else sp.Integer(0)
    return dict(ray=j, lower=lower, upper=upper, interval=(lo, upper[j]))


def moments_to_atoms(moments, second, origin_ray=0):
    """Canonical law with one radial atom per page and a possible origin atom."""
    moments = list(map(exact, moments))
    Q, M = exact(second), sp.simplify(sum(moments))
    if any(not nonnegative(m) for m in moments) or not nonnegative(Q-M*M):
        raise ValueError("Infeasible moments")
    if M == 0:
        if Q != 0:
            raise ValueError("Zero radial first moment forces zero second moment")
        return [Atom(sp.Integer(1), origin_ray, sp.Integer(0))]
    result = [Atom(sp.simplify(m*M/Q), j, sp.simplify(Q/M))
              for j, m in enumerate(moments) if m != 0]
    remaining = sp.simplify(1-M*M/Q)
    if remaining != 0:
        result.append(Atom(remaining, origin_ray, sp.Integer(0)))
    return result


def study_witness(study, target_ray, target_score, pages):
    """Realize any target folded score in the complete one-study interval."""
    if pages < 3:
        raise ValueError("Three pages are needed")
    j, a = target_ray, study.ray
    r, v, f = exact(study.radius), exact(study.variance), exact(target_score)
    if not (0 <= j < pages and 0 <= a < pages and nonnegative(r) and nonnegative(v)):
        raise ValueError("Invalid study summary or target page")
    Q = r*r+v
    active = positive(r) and a == j
    lo, hi = (r, r) if active else (-sp.sqrt(Q), -r)
    if not nonnegative(f-lo) or not nonnegative(hi-f):
        raise ValueError("Target score lies outside the feasible interval")
    moments = [sp.Integer(0)]*pages
    if active:
        moments[j] = r
    elif positive(r):
        c = next(k for k in range(pages) if k not in (a, j))
        M = -f
        moments[a], moments[c] = (M+r)/2, (M-r)/2
    elif f != 0:
        a, c = [k for k in range(pages) if k != j][:2]
        moments[a] = moments[c] = -f/2
    else:
        c = next(k for k in range(pages) if k != j)
        moments[j] = moments[c] = sp.sqrt(Q)/2
    return moments_to_atoms(moments, Q, a)


def pooled_witness(studies, weights, pages, radius):
    """Produce study laws attaining any point in the identified segment."""
    result = identified_interval(studies, weights, pages)
    j = result['ray']
    if j is None:
        # Any compatible laws attain the origin when all upper scores are <= 0.
        if exact(radius) != 0:
            raise ValueError("Only the origin is identified")
        j = 0
        return [study_witness(s, j, s.radius if positive(s.radius) and s.ray == j
                              else -exact(s.radius), pages) for s in studies]
    t = exact(radius)
    lo, hi = result['interval']
    if not nonnegative(t-lo) or not nonnegative(hi-t):
        raise ValueError("Requested radius lies outside the identified interval")
    L, U = result['lower'][j], result['upper'][j]
    theta = sp.Integer(0) if sp.simplify(U-L) == 0 else sp.simplify((t-L)/(U-L))
    laws = []
    for s in studies:
        r, v = exact(s.radius), exact(s.variance)
        active = positive(r) and s.ray == j
        low, high = (r, r) if active else (-sp.sqrt(r*r+v), -r)
        laws.append(study_witness(s, j, sp.simplify((1-theta)*low+theta*high), pages))
    return laws


if __name__ == '__main__':
    example = identified_interval([Study(0,1,0), Study(1,1,8)],
                                  [sp.Rational(3,4), sp.Rational(1,4)], 3)
    print(json.dumps({k: str(v) for k, v in example.items()}, indent=2))
