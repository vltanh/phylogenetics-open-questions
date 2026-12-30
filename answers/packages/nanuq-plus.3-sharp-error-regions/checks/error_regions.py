#!/usr/bin/env python3
"""Exact rational quartet-error regions and attaining confusion channels.

All vectors are normalized population probabilities. No confidence level or
whole-tree coherence is inferred from a quartet table.
"""
from fractions import Fraction as F
import argparse
import json


def probability(q):
    q = tuple(map(F, q))
    if len(q) != 3 or min(q) < 0 or sum(q) != 1:
        raise ValueError("expected three nonnegative probabilities summing exactly to one")
    return q


def apply_channel(p, M):
    return tuple(sum(p[i] * M[i][j] for i in range(3)) for j in range(3))


def reset_witness(p, q, epsilon):
    """Return a row-stochastic witness or None, using the survival criterion."""
    p, q, e = probability(p), probability(q), F(epsilon)
    if not 0 <= e <= 1:
        raise ValueError("epsilon must lie in [0,1]")
    residual = tuple(q[j] - (1 - e) * p[j] for j in range(3))
    if min(residual) < 0:
        return None
    if e == 0:
        assert p == q
        return tuple(tuple(F(i == j) for j in range(3)) for i in range(3))
    r = tuple(x / e for x in residual)
    return tuple(tuple((1 - e) * F(i == j) + e * r[j] for j in range(3)) for i in range(3))


def interval_witness(q, epsilon, major=0, lower=F(0), upper=F(1, 3)):
    q, e, L, U = probability(q), F(epsilon), F(lower), F(upper)
    if not (0 <= e <= 1 and 0 <= L <= U <= F(1, 2) and major in range(3)):
        raise ValueError("invalid probability, error cap, topology or minor interval")
    j, k = [x for x in range(3) if x != major]
    scale = 1 - e
    if not (scale * L <= q[j] and scale * L <= q[k]
            and abs(q[j] - q[k]) <= e and scale * (1 - 2 * U) <= q[major]):
        return None
    t = L if e == 1 else min(q[j], q[k], scale * U) / scale
    p = [t, t, t]
    p[major] = 1 - 2 * t
    M = reset_witness(p, q, e)
    assert M is not None
    return {"true": tuple(p), "minor_probability": t, "channel": M}


def tree_thresholds(q):
    q = probability(q)
    return tuple(max(abs(q[(i + 1) % 3] - q[(i + 2) % 3]), 1 - 3 * q[i]) for i in range(3))


def margins(q):
    q = probability(q)
    lo, mid, hi = sorted(q)
    return {"tree": mid - lo, "cut": min(mid - lo, hi - mid)}


def box_attainer(q, eta, kind="tree"):
    q, eta = probability(q), F(eta)
    if eta < 0:
        raise ValueError("eta must be nonnegative")
    order = sorted(range(3), key=lambda i: q[i])
    lo, mid, hi = order
    pair = (mid, lo)
    if kind == "cut" and q[hi] - q[mid] < q[mid] - q[lo]:
        pair = (hi, mid)
    elif kind not in ("tree", "cut"):
        raise ValueError("kind must be tree or cut")
    a, b = pair
    d = min(eta, (q[a] - q[b]) / 2)
    z = list(q)
    z[a] -= d
    z[b] += d
    return tuple(z)


def cycle_witness(q):
    """Return positive 4-cycle parameters, reordered so the minimum is last."""
    q = probability(q)
    order = sorted(range(3), key=lambda i: q[i], reverse=True)
    a0, a1, a2 = (q[i] for i in order)
    if not 0 < a2 < a1:
        return None
    g = (1 + a1 - a0) / 2
    a = 3 * a2 / (1 + a0 - a1)
    b = 3 * a2 / (1 + a1 - a0)
    return {"coordinate_order": order, "gamma": g, "survival_a": a, "survival_b": b}


def cycle_law(g, a, b):
    return ((1-g)*(1-2*a/3)+g*b/3,
            (1-g)*a/3+g*(1-2*b/3),
            (1-g)*a/3+g*b/3)


def encode(x):
    if isinstance(x, F):
        return str(x)
    if isinstance(x, dict):
        return {k: encode(v) for k, v in x.items()}
    if isinstance(x, (tuple, list)):
        return [encode(v) for v in x]
    return x


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("q", nargs=3, help="three exact fractions or decimal probabilities")
    ap.add_argument("--epsilon", type=F, default=F(0))
    ap.add_argument("--eta", type=F, default=F(0))
    ap.add_argument("--lower", type=F, default=F(0))
    ap.add_argument("--upper", type=F, default=F(1, 3))
    args = ap.parse_args()
    q = probability(args.q)
    mm = margins(q)
    out = {"observed": q, "epsilon": args.epsilon, "eta": args.eta,
           "fixed_tree_thresholds": tree_thresholds(q), "population_margins": mm,
           "minimum_margins_in_coordinate_box": {k: max(F(0), v-2*args.eta) for k, v in mm.items()},
           "interval_witnesses": [interval_witness(q, args.epsilon, i, args.lower, args.upper) for i in range(3)],
           "four_cycle_witness": cycle_witness(q)}
    print(json.dumps(encode(out), indent=2))

if __name__ == "__main__":
    main()
