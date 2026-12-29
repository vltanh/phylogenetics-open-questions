"""Exact ABBA and BABA laws from linked haplotypes or finite reproductive choices."""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path


def number(x):
    if isinstance(x, bool) or not isinstance(x, (str, int, F)):
        raise ValueError("Use integer or rational-string input.")
    return F(x)


def law(p, n):
    a = tuple(map(number, p))
    if len(a) != n or min(a, default=-1) < 0 or sum(a) != 1:
        raise ValueError("Expected a nonnegative probability row of the prescribed length.")
    return a


def dot(p, g):
    return sum((x*y for x, y in zip(p, g, strict=True)), F(0))


def tilt(p, w):
    mass = dot(p, w)
    if mass <= 0 or min(w) < 0:
        raise ValueError("Relative fitness must be nonnegative with positive mean.")
    return tuple(x*y/mass for x, y in zip(p, w, strict=True))


def counts(x, y, z):
    a = b = 0
    for i, j, k in zip(x, y, z, strict=True):
        a += (i, j, k) == ("0", "1", "1")
        b += (i, j, k) == ("1", "0", "1")
    return a, b


def validate(words):
    if (not words or not all(isinstance(x, str) and x and set(x) <= set("01") for x in words)
            or len({len(x) for x in words}) != 1):
        raise ValueError("Supply nonempty, equal-length strings of 0 and 1.")


def summarize(p, panel, n):
    table = defaultdict(F)
    for weight, (a, b) in zip(p, panel, strict=True):
        if weight:
            table[a, b] += weight
    if sum(table.values()) != 1 or min(table.values()) < 0:
        raise ValueError("The count distribution is invalid.")
    z = 1 - table.get((0, 0), F(0))
    out = dict(observation_probability=z, undefined_probability=1-z,
               count_law=[dict(ABBA=a, BABA=b, probability=t)
                          for (a, b), t in sorted(table.items())])
    if not z:
        return dict(out, conditional_mean=None, ratio_of_expected_counts=None)
    scores = defaultdict(F)
    for (a, b), t in table.items():
        if a+b:
            scores[F(a-b, a+b)] += t/z
    a = sum(i*t for (i, j), t in table.items())
    b = sum(j*t for (i, j), t in table.items())
    lower, upper = max(0, a/n, z-b), min(z, a, z-b/n)
    return dict(out, conditional_mean=sum(v*t for v, t in scores.items()),
                ratio_of_expected_counts=(a-b)/(a+b),
                sharp_mean_range_given_counts_and_Z=[2*lower/z-1, 2*upper/z-1],
                conditional_law=[dict(score=v, probability=t) for v, t in sorted(scores.items())])


def linked(data):
    h, mask = data["haplotypes"], data["masks"]
    if not h or not mask:
        raise ValueError("Supply haplotypes and masks.")
    validate(h + mask)
    p, z = law(data["base"], len(h)), law(data["mask_law"], len(mask))
    W = [tuple(map(number, row)) for row in data["viability"]]
    if (len(W) != len(p) or any(len(row) != len(p) or min(row) < 0 for row in W)
            or any(W[i][j] != W[j][i] for i, j in product(range(len(p)), repeat=2))):
        raise ValueError("Diploid viability must be symmetric, square and nonnegative.")
    w = tuple(dot(p, row) for row in W)
    q = tilt(p, w)
    states = list(product(range(len(p)), range(len(p)), range(len(z))))
    c = [counts(h[i], h[j], mask[k]) for i, j, k in states]
    n = len(h[0])
    def report(row):
        mass = [p[i]*row[j]*z[k] for i, j, k in states]
        freq = [sum((t for t, a in zip(row, h) if a[i] == "1"), F(0)) for i in range(n)]
        return dict(summarize(mass, c, n), derived_frequencies=freq)
    return dict(marginal_fitness=w, selected_chromosomes=q,
                neutral=report(p), selected=report(q))


def step(row, fitness, f0, response):
    """Neutral continuation and the selected change from that continuation."""
    q = tilt(row, fitness)
    baseline = dot(row, f0)
    covariance = dot(row, [w*(y-baseline) for w, y in zip(fitness, f0, strict=True)])
    return baseline, covariance / dot(row, fitness) + dot(q, response)


def backwards(stages, f, start):
    current, change = tuple(f), (F(0),)*len(f)
    for base, fit, _ in reversed(stages):
        rows = [step(p, w, current, change) for p, w in zip(base, fit, strict=True)]
        current, change = zip(*rows)
    return current[start], change[start]


def forward(stages, n, start, selected):
    masses = [F(i == start) for i in range(n)]
    for base, fit, _ in stages:
        rows = [tilt(p, w) for p, w in zip(base, fit, strict=True)] if selected else base
        masses = [dot(masses, col) for col in zip(*rows, strict=True)]
    return masses


def upper_rows(p, order):
    n = len(p)
    for u in product((F(0), F(1)), repeat=n):
        if dot(p, u) and all(u[i] <= u[j] for i, j in order):
            yield u, tilt(p, u)


def maximize(stages, u, v, start):
    """Maximize a ratio over ordered rows by strict threshold tests."""
    a, _ = backwards(stages, u, start)
    b, _ = backwards(stages, v, start)
    if b == 0:
        return None
    r = a/b
    while True:
        a, b = u, v
        for base, _, orders in reversed(stages):
            new = []
            for row, order in zip(base, orders, strict=True):
                candidates = ((dot(p, a), dot(p, b)) for _, p in upper_rows(row, order))
                new.append(max(candidates, key=lambda t: (t[0]-r*t[1], t[1])))
            a, b = zip(*new)
        if a[start] <= r*b[start]:
            return r
        if b[start] <= 0:
            raise ValueError("Numerator must vanish on zero-denominator outcomes.")
        r = a[start]/b[start]


def history(data, optimize=False):
    panels = data["panels"]
    if not panels or not all(len(x) == 3 for x in panels):
        raise ValueError("Each terminal panel must specify P1, P2 and P3.")
    validate([x for row in panels for x in row])
    counts_by_state = [counts(*t) for t in panels]
    n, k, start = len(panels), len(panels[0][0]), data["start"]
    if type(start) != int or start not in range(n):
        raise ValueError("Invalid initial state.")
    stages = []
    for stage in data["steps"]:
        base = [law(row, n) for row in stage["base"]]
        fitness = [tuple(map(number, row)) for row in stage["fitness"]]
        orders = stage.get("order", [[] for _ in range(n)])
        if not len(base) == len(fitness) == len(orders) == n:
            raise ValueError("Supply one transition, fitness and order row per state.")
        for row, w, order in zip(base, fitness, orders, strict=True):
            if (len(w) != n or any(len(x) != 2 for x in order)
                    or any(type(i) != int or i not in range(n) for x in order for i in x)
                    or any(w[i] > w[j] for i, j in order)):
                raise ValueError("Invalid fitness or order constraints.")
            tilt(row, w)
        stages.append((base, fitness, orders))
    neutral, selected = [summarize(forward(stages, n, start, on), counts_by_state, k)
                         for on in (False, True)]
    result = dict(neutral=neutral, selected=selected)
    u = tuple(F(a-b, a+b) if a+b else F(0) for a, b in counts_by_state)
    v = tuple(F(a+b > 0) for a, b in counts_by_state)
    z0, z1 = neutral["observation_probability"], selected["observation_probability"]
    if z0 and z1:
        c = neutral["conditional_mean"]
        _, change = backwards(stages, tuple(x-c*y for x, y in zip(u, v)), start)
        if change/z1 != selected["conditional_mean"] - c:
            raise ArithmeticError("The backward response disagrees with the panel law.")
        result["mean_response"] = change/z1
    if optimize:
        result["sharp_ordered_mean_range"] = [
            -maximize(stages, tuple(-x for x in u), v, start),
            maximize(stages, u, v, start)] if z0 else None
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("--optimize", action="store_true",
                        help="Optimize the finite-history mean over upper sets.")
    args = parser.parse_args()
    try:
        data = json.loads(args.model.read_text(), parse_float=F)
        if "steps" in data:
            out = history(data, args.optimize)
        elif args.optimize:
            parser.error("Optimization takes a finite-history model.")
        else:
            out = linked(data)
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(json.dumps(out, default=str, indent=2))


if __name__ == "__main__":
    main()
