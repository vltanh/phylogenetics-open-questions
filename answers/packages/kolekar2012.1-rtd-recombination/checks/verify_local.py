#!/usr/bin/env python3
"""Exact finite tests against independent word, history and rank enumeration."""

from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, groupby, product
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from local_rtd import (
    code, costs, cutoff, feasible, fit, localize, pvalue, readout, regret, templates as scale_templates, windows,
)
from rtd_mosaic import long_run_sequence


def changes(z):
    return tuple(i for i in range(1, len(z)) if z[i] != z[i-1])


def gaps(s, w):
    starts = [match.start() for match in re.finditer(re.escape(w), s)]
    return [b - a - len(w) for a, b in zip(starts, starts[1:])]


def vector(s, panel):
    out = []
    for w in panel:
        g = gaps(s, w)
        mean = Fraction(sum(g), len(g) or 1)
        var = sum(((t-mean)**2 for t in g), Fraction()) / (len(g) or 1)
        out.extend((mean, var))
    return out


def all_profiles(k, s):
    return tuple(tuple(sorted(gaps(s, "".join(w))))
                 for i in range(1, k+1) for w in product("AC", repeat=i))


def fibres():
    for k in (1, 2, 3):
        by_key, by_profile = {}, {}
        for length in range(k, k+4):
            for m in range(5):
                for runs in product(range(k, k+3), repeat=m):
                    key = (length, tuple(sorted(runs)), (runs[:1], runs[-1:]) if k >= 2 else None)
                    profile = all_profiles(k, long_run_sequence(length, list(runs)))
                    assert by_key.setdefault(key, profile) == profile
                    assert by_profile.setdefault(profile, key) == key


def tiles():
    for k in (1, 2, 3, 5):
        templates = ("C" + "A"*k + "C", "C" + "A"*(k+1))
        panel = ("C", "A", "AA", "AC", "CA", "CC", "TT")
        u, v = (vector(t, panel) for t in templates)
        d = sum((a-b)**2 for a, b in zip(u, v))
        assert d == k*k
        for size in range(1, k+3):
            for w in map(''.join, product('AC', repeat=size)):
                if w != 'C':
                    assert vector(templates[0], [w]) == vector(templates[1], [w]) == [0, 0]
        for m in range(1, 7):
            parents = [code(k, (a,)*m) for a in (0, 1)]
            group = all_profiles(k, parents[0])
            for z in product(range(2), repeat=m):
                s = code(k, z)
                assert len(s) == 5*k + m*(4*k+1)
                assert all_profiles(k, s) == group
                assert readout(k, s) == z
                blocks = windows(k, s)
                assert blocks == tuple(templates[a] for a in z)
                runs = [k] + [t for a in z for t in (k+a, k+1-a)] + [k]
                assert s == long_run_sequence(k, runs)
                for i, a in enumerate(z):
                    pos = 3*k-1 + i*(4*k+1)
                    assert s[pos:pos+4*k+1] == parents[a][pos:pos+4*k+1]
                c = costs(blocks, templates, panel + ("C",))
                assert c == tuple((d, 0) if a else (0, d) for a in z)
                tau = d/3
                solution = fit(c, tau)
                assert solution.path == z
                assert solution.gain == d*min(z.count(0), z.count(1))-tau*len(changes(z))
                assert (solution.gain > 0) == bool(changes(z))
        # For any fixed word length through k, compare scaled windows and ranks.
        for width in range(1, k+1):
            refs = scale_templates(k, width)
            words = tuple(map("".join, product("AC", repeat=width)))
            vec = [vector(s, words) for s in refs]
            gap = sum((a-b)**2 for a, b in zip(*vec))
            assert gap >= k*k
            scores = {}
            for z in product(range(2), repeat=3):
                s = code(k, z)
                blocks = windows(k, s, width)
                assert blocks == tuple(refs[a] for a in z)
                assert readout(k, s, width) == z
                result = fit(costs(blocks, refs, words), Fraction(k*k, 3))
                assert result.path == z
                scores[z] = result.gain
            pure = [v for z, v in scores.items() if not changes(z)]
            for z, v in scores.items():
                assert pvalue(pure, v) == (Fraction(1, 3) if changes(z) else 1)
        for z in product(range(2), repeat=2):
            tau = Fraction(3*k*k, 4)
            c = costs(windows(k, code(k, z)), templates, panel)
            assert fit(c, tau).gain == (d-tau if z[0] != z[1] else 0)
        z = (0, 1, 0)
        c = costs(windows(k, code(k, z)), templates, panel)
        assert regret(c, d/2, (0, 0, 0)) == regret(c, d/2, z) == 0
        assert regret(c, d, z) > 0


def dynamic():
    for q, m in ((1, 1), (2, 3), (3, 2)):
        labels = tuple(range(q))
        for loss in product((-1, 0, 2), repeat=m*q):
            c = [loss[i:i+q] for i in range(0, len(loss), q)]
            tau = Fraction(1 + (loss[0] + loss[-1]) % 4, 2)
            values = {z: sum(row[a] for row, a in zip(c, z)) + tau*len(changes(z))
                      for z in product(labels, repeat=m)}
            out = fit(c, tau)
            assert out.optimum == min(values.values()) == values[out.path]
            assert out.pure == min(values[(a,)*m] for a in labels)
            assert out.gain >= 0
            eps = Fraction((loss[0] + 1) % 3, 2)
            eligible = {z for z, value in values.items() if value <= out.optimum + eps}
            assert regret(c, tau, out.path) == 0
            for b in range(1, m):
                pairs = {z[b-1:b+1] for z in eligible}
                for a, d in product(labels, repeat=2):
                    mask = [labels] * m
                    mask[b-1], mask[b] = (a,), (d,)
                    assert feasible(c, tau, eps, mask) == ((a, d) in pairs)
            assert not feasible(c, tau, eps, [()] * m)
    # Include a fractional loss, a tie at zero penalty and a nonzero regret.
    c = ((Fraction(1, 3), 0), (0, Fraction(1, 3)), (0, 0))
    assert fit(c, 0).gain == Fraction(1, 3)
    assert regret(c, 0, (0, 1, 0)) == Fraction(2, 3)


def stability():
    # Exhaustive paths include returning labels and arbitrarily close jumps.
    labels = tuple(range(3))
    m = 5
    histories = list(product(labels, repeat=m))
    stats = [(y, changes(y)) for y in histories]
    for z, b in stats:
        for y, d in stats:
            h = sum(a != v for a, v in zip(z, y))
            assert len(b) <= len(d) + 2*h
            for r in (1, 2, 3):
                if any(min(i, m-i) < r for i in b):
                    continue
                minimum = min((v-u for u, v in zip(b, b[1:])), default=2*m)
                if minimum >= 2*r:
                    assert r*len(b) <= h + r*len(d)
                if minimum >= r and h < r and len(d) <= len(b):
                    assert len(b) == len(d)
                    assert sum(abs(u-v) for u, v in zip(b, d)) <= h
                    assert all(z[u-1:u+1] == y[v-1:v+1] for u, v in zip(b, d))

    z = (0,)*3 + (1,)*6 + (2,)*3
    gamma, tau, r = 6, 8, 3
    # A misleading slot can move a boundary without changing label order.
    displaced = False
    for bad in range(len(z)):
        c = [[gamma * (a != truth) for a in labels] for truth in z]
        c[bad][z[bad]] = 2
        c[bad][(z[bad]+1) % 3] = 0
        budget = sum(max(0, row[t] + gamma - min(v for a, v in enumerate(row) if a != t))
                     for row, t in zip(c, z))
        out = fit(c, tau)
        assert out.gain >= (gamma*r-tau)*len(changes(z))-budget
        assert regret(c, tau, z) <= budget
        assert budget < gamma + tau and budget+tau < gamma*r
        b, d = changes(z), changes(out.path)
        assert len(d) == len(b)
        displaced |= b != d
        assert sum(abs(u-v) for u, v in zip(b, d))*gamma <= budget
        assert sum(a != v for a, v in zip(z, out.path))*gamma <= budget
    assert displaced


def calibration():
    for n in range(1, 7):
        for scores in product((0, 1, 3), repeat=n):
            others = [scores[:i]+scores[i+1:] for i in range(n)]
            ranks = [pvalue(other, s) for s, other in zip(scores, others)]
            for k in range(n+1):
                assert sum(r <= Fraction(k, n) for r in ranks) <= k
                if 0 < k < n:
                    for i, r in enumerate(ranks):
                        assert (r > Fraction(k, n)) == (scores[i] <= cutoff(others[i], k))


def admissible(q, m, e):
    r = 2*e+1
    cases = defaultdict(list)
    for z in product(range(q), repeat=m):
        if any(len(tuple(g)) < r for _, g in groupby(z)):
            continue
        for delta in range(e+1):
            for bad in combinations(range(m), delta):
                for values in product(range(q), repeat=delta):
                    if any(a == z[i] for a, i in zip(values, bad)):
                        continue
                    x = list(z)
                    for i, a in zip(bad, values):
                        x[i] = a
                    cases[tuple(x)].append(z)
    for x in product(range(q), repeat=m):
        result = localize(x, e, q)
        assert (result is None) == (x not in cases)
        if result is None:
            continue
        ys = cases[x]
        assert all(result.labels == tuple(a for a, _ in groupby(z)) for z in ys)
        expected = tuple(map(frozenset, zip(*(changes(z) for z in ys))))
        assert result.positions == expected
        for z in ys:
            assert len(result.estimates) == len(changes(z))
            assert all(abs(u-v) <= e for u, v in zip(result.estimates, changes(z)))
        for z, y in combinations(ys, 2):
            shift = sum(abs(b-d) for b, d in zip(changes(z), changes(y)))
            assert shift <= sum(a != b for a, b in zip(z, y)) <= 2*e


def sharpness():
    for e in range(1, 6):
        m = 2*e+1
        x = (0,)*(m+e) + (1,)*(m+e)
        result = localize(x, e, 2)
        assert result.positions == (frozenset(range(m, m+2*e+1)),)
        assert result.estimates == (m+e,)
        y = (0,)*(3*e) + (1,)*e
        for z in ((0,)*(4*e), (0,)*(2*e)+(1,)*(2*e)):
            calls = readout(1, code(1, y))
            assert sum(a != b for a, b in zip(calls, z)) == e


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    fibres()
    tiles()
    dynamic()
    stability()
    calibration()
    for m in range(1, 12):
        for e in range(3):
            admissible(2, m, e)
    for m in range(1, 8):
        admissible(3, m, 1)
    admissible(3, 6, 0)
    sharpness()
    print("PASS fibres, tiles, path fits, mask projections, ranks and sharp error bounds")


if __name__ == "__main__":
    main()
