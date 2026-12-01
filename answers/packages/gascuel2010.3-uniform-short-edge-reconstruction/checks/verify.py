#!/usr/bin/env python3
"""Exact independent checks. This does not invoke Lean or certify its elaboration."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]


def fitch(s, t):
    return (s & t) or (s | t)


def err(s, a):
    return int(s != frozenset([a])), int(a not in s)


def reward(s, a):
    return Q(1, len(s)) if a in s else Q(0)


def effective_exclusion(s, a):
    return Q(int(a not in s) * (1 + int(len(s) != 1)), 2)


def mf(d1, c1, d2, c2):
    return c1 * (1 - d2) + (1 - d1) * c2 + d1 * d2


def mc(d1, c1, d2, c2):
    return c1 * d2 + d1 * c2 - c1 * c2


def set_checks():
    count = 0
    for r in range(1, 9):
        subsets = [frozenset(i for i in range(r) if mask >> i & 1)
                   for mask in range(1 << r)]
        for s, t in product(subsets, repeat=2):
            d1, c1 = err(s, 0)
            d2, c2 = err(t, 0)
            d, c = err(fitch(s, t), 0)
            assert d <= mf(d1, c1, d2, c2)
            assert c <= mc(d1, c1, d2, c2)
            assert 1 - reward(fitch(s, t), 0) <= mf(
                d1, effective_exclusion(s, 0), d2, effective_exclusion(t, 0))
            for a in range(r):
                assert effective_exclusion(s, 0) <= Q(1 + err(s, a)[0], 2)
            if s and t:
                assert fitch(s, t)
            count += 1
    return count


def add(a, b):
    n = max(len(a), len(b))
    return tuple((a[i] if i < len(a) else Q(0)) +
                 (b[i] if i < len(b) else Q(0)) for i in range(n))


def scale(c, a):
    return tuple(c * x for x in a)


def mul(a, b):
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return tuple(out)


def power(a, n):
    out = (Q(1),)
    for _ in range(n):
        out = mul(out, a)
    return out


def equal_poly(a, b):
    return all(x == 0 for x in add(a, scale(-1, b)))


def polynomial_checks():
    one, p = (Q(1),), (Q(0), Q(1))
    q = (Q(1), Q(-16))
    x = add(scale(5, p), scale(-4, power(p, 2)))
    y = add(add(p, scale(14, power(p, 2))), scale(-14, power(p, 3)))
    f = add(scale(2, mul(y, add(one, scale(-1, x)))), power(x, 2))
    g = add(scale(2, mul(x, y)), scale(-1, power(y, 2)))
    pd = (Q(0),)
    for i, c in enumerate([123, 5384, 2438, 240, 7]):
        pd = add(pd, scale(c, power(q, i)))
    pc = (Q(0),)
    for i, c in enumerate([337, 58588, 21126, 1820, 49]):
        pc = add(pc, scale(c, power(q, i)))
    assert equal_poly(add(scale(4, p), scale(-1, f)), scale(Q(1, 4096), mul(p, pd)))
    assert equal_poly(add(scale(14, power(p, 2)), scale(-1, g)),
                      scale(Q(1, 16384), mul(power(p, 2), pc)))
    refined = add(add(scale(2, p), scale(43, power(p, 2))), scale(-1, f))
    assert equal_poly(refined, mul(power(p, 3), (Q(200), Q(-268), Q(112))))
    h = add(add(scale(Q(1, 2), p), scale(16, power(p, 2))), scale(-14, power(p, 3)))
    ordinary = add(scale(2, mul(h, add(one, scale(-1, x)))), power(x, 2))
    ordinary_slack = add(add(p, scale(52, power(p, 2))), scale(-1, ordinary))
    assert equal_poly(ordinary_slack, mul(power(p, 3), (Q(224), Q(-284), Q(112))))
    count = 0
    for i in range(1001):
        z = Q(i, 16000)
        d, c = 4 * z, 14 * z * z
        xx, yy = z + (1 - z) * d, z + (1 - z) * c
        assert 0 <= c <= d <= 1
        assert mf(xx, yy, xx, yy) <= d
        assert mc(xx, yy, xx, yy) <= c
        assert mf(xx, yy, xx, yy) <= 2 * z + 43 * z * z
        h = (1 - z) * c + z * (1 + d) / 2
        assert mf(xx, h, xx, h) <= z + 52 * z * z
        count += 1
    return {"coefficient_identities": 4, "rational_parameter_points": count}


@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    return tuple((l, r) for i in range(1, n)
                 for l in shapes(i) for r in shapes(n - i))


def decorate(shape, r, p, mode, counter):
    if shape is None:
        return None

    def matrix():
        e = next(counter)
        rows = []
        for a in range(r):
            q = p if mode == "symmetric" else p * Q(1 + ((e + a) % 3), 3)
            row = [Q(0)] * r
            row[a] = 1 - q
            if mode == "symmetric":
                for b in range(r):
                    if b != a:
                        row[b] = q / (r - 1)
            else:
                row[(a + 1 + e % (r - 1)) % r] = q
            assert sum(row) == 1 and min(row) >= 0 and 1 - row[a] <= p
            rows.append(tuple(row))
        return tuple(rows)

    kl, kr = matrix(), matrix()
    return kl, decorate(shape[0], r, p, mode, counter), kr, decorate(shape[1], r, p, mode, counter)


def recursive_law(tree, a):
    if tree is None:
        return {frozenset([a]): Q(1)}
    kl, left, kr, right = tree

    def transported(k, child):
        out = defaultdict(Q)
        for b, prob in enumerate(k[a]):
            if not prob:
                continue
            for s, weight in recursive_law(child, b).items():
                out[s] += prob * weight
        return out

    out = defaultdict(Q)
    for (s, x), (t, y) in product(transported(kl, left).items(), transported(kr, right).items()):
        out[fitch(s, t)] += x * y
    return dict(out)


def whole_histories(tree, a):
    """Enumerate all hidden vertex states, retaining leaves, without Fitch operations."""
    if tree is None:
        yield (a,), Q(1)
        return
    kl, left, kr, right = tree
    for b, ql in enumerate(kl[a]):
        for c, qr in enumerate(kr[a]):
            if not ql or not qr:
                continue
            for wl, pl in whole_histories(left, b):
                for wr, pr in whole_histories(right, c):
                    yield wl + wr, ql * qr * pl * pr


def leaf_fitch(shape, word):
    leaves = iter(word)

    def visit(t):
        if t is None:
            return frozenset([next(leaves)])
        return fitch(visit(t[0]), visit(t[1]))

    result = visit(shape)
    assert next(leaves, None) is None
    return result


def model_checks():
    from itertools import count
    models = histories = 0
    extrema = {"max_D_over_p": Q(0), "max_C_over_p_squared": Q(0), "max_uniform_error_over_p": Q(0)}
    for r, p, mode in product([2, 3, 4], [Q(0), Q(1, 100), Q(1, 16)], ["symmetric", "heterogeneous"]):
        for n in range(1, 5):
            for shape in shapes(n):
                tree = decorate(shape, r, p, mode, count())
                for a in range(r):
                    rec = recursive_law(tree, a)
                    direct = defaultdict(Q)
                    for word, weight in whole_histories(tree, a):
                        direct[leaf_fitch(shape, word)] += weight
                        histories += 1
                    assert dict(direct) == rec
                    assert sum(rec.values()) == 1 and all(s for s in rec)
                    d = sum(weight * err(s, a)[0] for s, weight in rec.items())
                    c = sum(weight * err(s, a)[1] for s, weight in rec.items())
                    acc = sum(weight * reward(s, a) for s, weight in rec.items())
                    assert d <= min(4 * p, 2 * p + 43 * p * p)
                    assert c <= 14 * p * p
                    assert 1 - acc <= p + 52 * p * p
                    if p:
                        extrema["max_D_over_p"] = max(extrema["max_D_over_p"], d / p)
                        extrema["max_C_over_p_squared"] = max(extrema["max_C_over_p_squared"], c / (p * p))
                        extrema["max_uniform_error_over_p"] = max(extrema["max_uniform_error_over_p"], (1 - acc) / p)
                    if n == 2 and mode == "symmetric":
                        assert d == 2 * p - p * p and acc == 1 - p
                    models += 1
    return {"conditional_model_profiles": models, "complete_vertex_histories": histories,
            "observed_ratios_in_finite_checks_only": {k: str(v) for k, v in extrema.items()}}


def main():
    results = {"status": "PASS", "lean_compiled": False,
               "exhaustive_set_pairs": set_checks(),
               "polynomials": polynomial_checks(), "models": model_checks()}
    results["verification_script_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    target = ROOT / "checks" / "results.json"
    target.write_text(json.dumps(results, indent=2) + "\n")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
