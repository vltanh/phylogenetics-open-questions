#!/usr/bin/env python3
"""Exhaust the finite bootstrap and certify nonstar topology choices."""

from decimal import Decimal, localcontext
from itertools import product
import json
from math import factorial, isqrt, prod
from pathlib import Path
import sys


# Historical rows are Eskimo, Bantu, English, Korean. Columns are the five
# loci in published order. These are the tabulated chords in units of 1/10000.
CHORDS = (
    (2568, 6886, 2211, 4957, 0),
    (1816, 4611, 2828, 2159, 0),
    (1868, 1457, 3021, 2858, 1131),
    (1092, 4787, 1549, 2896, 0),
    (2258, 6132, 1023, 6871, 1131),
    (2167, 4374, 2280, 4921, 1131),
)
PAIRS = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
SPLITS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))
SCALE = 10**18
TOTAL = 5**5


def root_interval(square):
    """Bounds for sqrt(square), with endpoints over a common exact scale."""
    scaled_square = square * SCALE**2 // 10**8
    floor = isqrt(scaled_square)
    return floor, floor + (floor * floor != scaled_square)


def fit(counts, corrected):
    rows = [list(row) for row in CHORDS]
    if corrected:
        rows[4][3] = 7463
    squares = dict(zip(PAIRS, (sum(c * d*d for c, d in zip(counts, row)) for row in rows)))

    def square(a, b):
        return squares[tuple(sorted((a, b)))]

    bounds = [root_interval(n) for n in squares.values()]
    intervals = dict(zip(PAIRS, bounds))
    chords = {pair: Decimal(lo + hi) / (2 * SCALE) for pair, (lo, hi) in intervals.items()}
    lo = [sum(intervals[p][0] for p in PAIRS if p in ((a, b), (c, d)))
          for a, b, c, d in SPLITS]
    hi = [sum(intervals[p][1] for p in PAIRS if p in ((a, b), (c, d)))
          for a, b, c, d in SPLITS]
    split = min(range(3), key=lo.__getitem__)
    star = counts == (0, 0, 0, 0, 5)
    if star:
        assert len({tuple(sorted((square(a, b), square(c, d))))
                    for a, b, c, d in SPLITS}) == 1
    else:
        assert all(hi[split] < lo[t] for t in range(3) if t != split), counts

    def abs_interval(lower, upper):
        return (0 if lower <= 0 <= upper else min(abs(lower), abs(upper)),
                max(abs(lower), abs(upper)))

    residual = [abs_interval(lo[(s + 1) % 3] - hi[(s + 2) % 3],
                             hi[(s + 1) % 3] - lo[(s + 2) % 3])
                for s in range(3)]
    raw = min(range(3), key=lambda s: residual[s][0])
    if not star:
        assert all(residual[raw][1] < residual[t][0] for t in range(3) if t != raw), counts

    def d(a, b):
        return chords[tuple(sorted((a, b)))]

    def pendant(a, b, c, e):
        return (2*d(a, b) + d(a, c) + d(a, e) - d(b, c) - d(b, e)) / 4

    a, b, c, e = SPLITS[split]
    pendants = dict(zip((a, b, c, e),
        (pendant(a, b, c, e), pendant(b, a, c, e), pendant(c, e, a, b), pendant(e, c, a, b))))
    if star:
        # Exact star has length zero at the first three tips.
        assert all(square(i, j) == 0 for i, j in PAIRS if j != 3)
        assert len({square(i, 3) for i in range(3)}) == 1
        pendants = {0: Decimal(0), 1: Decimal(0), 2: Decimal(0), 3: d(0, 3)}
    else:
        # Each coefficient has absolute sum 6/4, so midpoint error < 2/SCALE.
        assert min(pendants.values()) * SCALE > 2, counts

    def opposite(s):
        a, b, c, e = SPLITS[s]
        return d(a, b) + d(c, e)

    central = (sum(opposite(s) for s in range(3)) - 3 * opposite(split)) / 4
    if not star and raw != split:
        # If an unconstrained optimum chooses another split here, it is inadmissible.
        assert sum(hi) - 3 * lo[raw] < 0, counts
    return None if star else split, Decimal(0) if star else central, tuple(pendants[i] for i in range(4)), raw


def stats(weighted_points):
    total = sum(weight for weight, point in weighted_points)
    if not total:
        return None
    mean = sum(weight * point for weight, point in weighted_points) / total
    sd = (sum(weight * (point - mean)**2 for weight, point in weighted_points) / total).sqrt()
    return {"mean": f"{mean:.8f}", "sd": f"{sd:.8f}"}


def summarize(corrected):
    law = {}
    for counts in product(range(6), repeat=5):
        if sum(counts) == 5:
            multiplicity = factorial(5) // prod(map(factorial, counts))
            law[counts] = multiplicity, fit(counts, corrected)
    assert len(law) == 126
    assert sum(multiplicity for multiplicity, values in law.values()) == TOTAL
    result = {
        "selected_topology_weights": [
            sum(m for m, (s, q, pendants, raw) in law.values() if s == t)
            for t in (0, 1, 2, None)
        ],
        "raw_rss_disagreements_excluding_star": [
            len([1 for m, (s, q, pendants, raw) in law.values() if s is not None and s != raw]),
            sum(m for m, (s, q, pendants, raw) in law.values() if s is not None and s != raw),
        ],
        "pendant": [
            stats([(m, pendants[tip]) for m, (s, q, pendants, raw) in law.values()])
            for tip in range(4)
        ],
        "zero_extended_central": [
            stats([(m, q if s == t else Decimal(0)) for m, (s, q, pendants, raw) in law.values()])
            for t in range(3)
        ],
        "conditional_central": [
            stats([(m, q) for m, (s, q, pendants, raw) in law.values() if s == t])
            for t in range(3)
        ],
        "observed": {},
    }
    s, q, pendants, raw = law[(1, 1, 1, 1, 1)][1]
    result["observed"] = {
        "split": s + 1, "central": f"{q:.8f}",
        "pendants": [f"{p:.8f}" for p in pendants],
    }
    return result


def main():
    with localcontext() as context:
        context.prec = 50
        result = {"denominator": TOTAL, "corrected": summarize(True), "as_printed": summarize(False)}
    assert result["corrected"]["selected_topology_weights"] == [0, 56, 3068, 1]
    assert result["corrected"]["raw_rss_disagreements_excluding_star"] == [7, 125]
    if "--write" in sys.argv:
        Path(__file__).with_name("results.json").write_text(json.dumps(result, indent=2) + "\n")
    else:
        expected = json.loads(Path(__file__).with_name("results.json").read_text())
        assert expected == result
    # Verify the zero-extended atom contribution for each split to output precision.
    for variant in ("corrected", "as_printed"):
        row = result[variant]
        for mass, total, conditional in zip(row["selected_topology_weights"],
                                          row["zero_extended_central"], row["conditional_central"]):
            if conditional is None:
                assert mass == 0 and Decimal(total["sd"]) == 0
                continue
            p = Decimal(mass) / TOTAL
            sd = Decimal(total["sd"])
            within = Decimal(conditional["sd"])
            mean = Decimal(conditional["mean"])
            assert abs(sd*sd - (p * within*within + p*(1-p)*mean*mean)) < Decimal("1e-8")
    print("Checked both 126-vector laws, certified their split choices, and reproduced their moments.")


if __name__ == "__main__":
    main()
