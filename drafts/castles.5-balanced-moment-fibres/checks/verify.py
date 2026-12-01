#!/usr/bin/env python3
"""Independent literal-coalescent replay and exact algebraic certificates.

The first check does not use the CASTLES moment formulas. It constructs the
two cherry populations, enumerates Kingman merger histories above the root,
suppresses the degree-two root by identifying complementary edge splits,
and averages the resulting five unrooted edge lengths by topology.
"""
from __future__ import annotations

import itertools
import json
from pathlib import Path

import sympy as S

ROOT = Path(__file__).resolve().parents[1]
TAXA = frozenset(range(4))
R = S.Rational
x, y, t, u, a, b, c, la, lb, lc, ld = S.symbols(
    "x y t u a b c la lb lc ld", positive=True
)


def root_histories(active, edges, probability):
    """Every root-population history with exact conditional mean edge lengths."""
    if len(active) == 1:
        yield probability, edges
        return
    k = len(active)
    rate = k * (k - 1) // 2
    advanced = {cluster: length + c / rate for cluster, length in active.items()}
    for left, right in itertools.combinations(tuple(active), 2):
        nxt = {cl: le for cl, le in advanced.items() if cl not in (left, right)}
        nxt[left | right] = S.Integer(0)
        finished = dict(edges)
        finished[left], finished[right] = advanced[left], advanced[right]
        yield from root_histories(nxt, finished, probability / rate)


def cherry(i, j, duration, survival, rate, li, lj, success):
    if success:
        # E[W | W < duration], W exponential of rate one.
        wait = (1 - (duration + 1) * survival) / (1 - survival)
        edges = {frozenset([i]): li + rate * wait,
                 frozenset([j]): lj + rate * wait}
        active = {frozenset([i, j]): rate * (duration - wait)}
        return 1 - survival, active, edges
    return survival, {frozenset([i]): li + rate * duration,
                      frozenset([j]): lj + rate * duration}, {}


def literal_means():
    mass = [S.Integer(0), S.Integer(0)]  # nonmatching, matching
    totals = [[S.Integer(0) for _ in range(5)] for _ in range(2)]
    count = 0
    for left_ok, right_ok in itertools.product((False, True), repeat=2):
        pl, al, el = cherry(0, 1, t, x, a, la, lb, left_ok)
        pr, ar, er = cherry(2, 3, u, y, b, lc, ld, right_ok)
        for prob, edges in root_histories(al | ar, el | er, pl * pr):
            count += 1
            # Suppressing the root merges its two complementary edge splits.
            lengths = [S.Integer(0) for _ in range(5)]
            internal_split = None
            for cluster, length in edges.items():
                complement = TAXA - cluster
                if len(cluster) == 1:
                    lengths[next(iter(cluster))] += length
                elif len(complement) == 1:
                    lengths[next(iter(complement))] += length
                else:
                    assert len(cluster) == len(complement) == 2
                    key = min(tuple(sorted(cluster)), tuple(sorted(complement)))
                    assert internal_split in (None, key)
                    internal_split = key
                    lengths[4] += length
            matching = int(internal_split == (0, 1))
            mass[matching] += prob
            for i in range(5):
                totals[matching][i] += prob * lengths[i]
    mass = [S.factor(v) for v in mass]
    assert S.simplify(mass[0] - 2 * x * y / 3) == 0
    assert S.simplify(mass[1] - (1 - 2 * x * y / 3)) == 0
    means = [[S.factor(v / mass[j]) for v in totals[j]] for j in range(2)]
    return count, means


def model(xx=x, yy=y, tt=t, uu=u, aa=a, bb=b, cc=c,
          leaves=(la, lb, lc, ld)):
    q = xx * yy
    d = 3 - 2 * q
    hx, hy = tt + xx - 1, uu + yy - 1
    na, nb = (leaves[i] + tt * aa + 2 * cc / 3 for i in (0, 1))
    nc, nd = (leaves[i] + uu * bb + 2 * cc / 3 for i in (2, 3))
    da = (-3 * aa * hx + cc * (3 * xx - q - 2)) / d
    dc = (-3 * bb * hy + cc * (3 * yy - q - 2)) / d
    di = (3 * aa * hx + 3 * bb * hy + 3 * cc * (q - xx - yy + 1)) / d
    return [na, nb, nc, nd, cc], [na + da, nb + da, nc + dc, nd + dc, cc + di]


def check_symbolic():
    histories, literal = literal_means()
    formula = model()
    for observed, expected in zip(sum(literal, []), sum(formula, [])):
        assert S.factor(observed - expected) == 0
    non, match = formula
    delta = [S.factor(match[i] - non[i]) for i in range(5)]
    kappa = S.factor((delta[4] + delta[0] + delta[2]) / c)
    assert S.factor(kappa - (x * y - 1) / (3 - 2 * x * y)) == 0
    assert S.factor((3 * kappa + 1) / (2 * kappa + 1) - x * y) == 0

    # A free coordinate, with independent log coordinates at this algebraic stage.
    z, v, tz, tv = S.symbols("z v tz tv", positive=True)
    q, d = x * y, 3 - 2 * x * y
    ar = (c * (3 * z - q - 2) - d * delta[0]) / (3 * (tz + z - 1))
    br = (c * (3 * q / z - q - 2) - d * delta[2]) / (3 * (tv + q / z - 1))
    leaves = [non[0] - tz * ar - 2 * c / 3,
              non[1] - tz * ar - 2 * c / 3,
              non[2] - tv * br - 2 * c / 3,
              non[3] - tv * br - 2 * c / 3]
    decoded = model(z, q / z, tz, tv, ar, br, c, leaves)
    for before, after in zip(sum(formula, []), sum(decoded, [])):
        assert S.factor(before - after) == 0
    return histories


def check_witnesses():
    L = S.symbols("L", positive=True)
    A, B = L - R(1, 2), 2 * L - R(3, 4)
    rows = []
    for aa, bb in ((10, 10), (11, 10), (10, 11)):
        ap, bp = (aa * A - R(1, 4)) / B, (bb * B + R(1, 4)) / A
        left = 30 + L * aa - 2 * L * ap
        right = 30 + 2 * L * bb - L * bp
        original = model(R(1, 2), R(1, 4), L, 2 * L, aa, bb, 1, (30,) * 4)
        other = model(R(1, 4), R(1, 2), 2 * L, L, ap, bp, 1,
                      (left, left, right, right))
        for v, w in zip(sum(original, []), sum(other, [])):
            assert S.factor(v - w) == 0
        assert S.factor((2 * L * ap - L * aa) + L * (aa + 2) / (4 * B)) == 0
        assert S.factor((L * bp - 2 * L * bb) - L * (bb + 1) / (4 * A)) == 0
        vals = [v.subs(L, S.log(2)).evalf(40) if isinstance(v, S.Expr) else v
                for v in [ap, bp, left, right, L * aa + 2 * L * bb, 2 * L * ap + L * bp]]
        assert all(v > 0 for v in vals)
        assert vals[-1] > vals[-2]
        rows.append({"a": aa, "b": bb, "new_a": str(vals[0]), "new_b": str(vals[1]),
                     "new_leaf_ab": str(vals[2]), "new_leaf_cd": str(vals[3]),
                     "old_internal": str(vals[4]), "new_internal": str(vals[5])})
    # Two independently variable gap directions prove linear-contrast necessity.
    gap_a = -L / (4 * B)
    gap_b = L / (4 * A)
    assert S.factor(gap_a * gap_b) != 0
    return rows


def check_positive_fibres():
    import math
    checked = 0
    for xx, yy, aa, bb, cc in itertools.product((0.2, 0.5, 0.8), (0.25, 0.6),
                                                (0.5, 2.0), (0.7, 3.0), (0.3, 1.0)):
        tt, uu = -math.log(xx), -math.log(yy)
        non, match = model(xx, yy, tt, uu, aa, bb, cc, (30.0,) * 4)
        q, d = xx * yy, 3 - 2 * xx * yy
        for dz in (-1e-5, 1e-5):
            z = xx + dz
            v = q / z
            tz, tv = -math.log(z), -math.log(v)
            ar = (cc * (3 * z - q - 2) - d * (match[0] - non[0])) / (3 * (tz + z - 1))
            br = (cc * (3 * v - q - 2) - d * (match[2] - non[2])) / (3 * (tv + v - 1))
            ls = (non[0] - tz * ar - 2 * cc / 3, non[1] - tz * ar - 2 * cc / 3,
                  non[2] - tv * br - 2 * cc / 3, non[3] - tv * br - 2 * cc / 3)
            assert min(ar, br, *ls) > 0
            new = model(z, v, tz, tv, ar, br, cc, ls)
            assert max(abs(v - w) for v, w in zip(non + match, sum(new, []))) < 1e-10
            checked += 1
    return checked


if __name__ == "__main__":
    histories = check_symbolic()
    witnesses = check_witnesses()
    replay = check_positive_fibres()
    result = {"status": "passed", "rooted_merger_histories": histories,
              "symbolic_moment_equalities": 10, "symbolic_fibre_equalities": 10,
              "positive_local_fibre_replays": replay, "witnesses": witnesses,
              "verification_record": "checks/root-verification.json"}
    (ROOT / "checks" / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
