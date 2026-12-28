"""Construct integer witnesses for the Lean checks of the published chord inputs."""

from itertools import product
from math import factorial, isqrt, prod
from verify import CHORDS, PAIRS, SPLITS


def vector(xs):
    return "![" + ", ".join(map(str, xs)) + "]"


def datum(c, corrected):
    mass = factorial(5) // prod(map(factorial, c))
    chords = [list(row) for row in CHORDS]
    if corrected:
        chords[4][3] = 7463
    lo = [isqrt(sum(n * d*d for n, d in zip(c, ds)) * 10**28) for ds in chords]
    s = [lo[i] + lo[5-i] for i in range(3)]
    gaps = [abs(s[(i+1) % 3] - s[(i+2) % 3]) for i in range(3)]
    raw = gaps.index(min(gaps))
    k = s.index(min(s))
    pick = "none" if len(set(s)) == 1 else f"some {k}"
    z = sum(s) - 3*s[k]
    a, b, d, e = SPLITS[k]
    totals = [sum(v for p, v in zip(PAIRS, lo) if i in p) for i in range(4)]
    tips = [None]*4
    for i, j in ((a, b), (b, a), (d, e), (e, d)):
        x = lo[PAIRS.index(tuple(sorted((i, j))))]
        tips[i] = 2*x + totals[i] - totals[j]
    return f"⟨{vector(c)}, {mass}, {pick}, {raw}, {vector(lo)}, {z}, {vector(tips)}⟩"


if __name__ == "__main__":
    for corrected in (True, False):
        name = "correctedRows" if corrected else "printedRows"
        print("def", name, ": List Datum :=")
        print("  [" + ",\n   ".join(datum(c, corrected) for c in
                                      product(range(6), repeat=5) if sum(c) == 5) + "]\n")
