"""Sharp fixed-horizon error tails with adaptive, arbitrarily coupled modules."""

from fractions import Fraction as F
from itertools import accumulate
from math import comb


def upper_chord(values, mean):
    """Evaluate the upper concave envelope over integer count support."""
    mean = F(mean)
    if not 0 <= mean <= len(values) - 1:
        raise ValueError("Mean outside count support.")
    # Monotone chain with slopes strictly decreasing on the upper hull.
    hull = []
    for i, y in enumerate(values):
        while len(hull) > 1:
            a, b = hull[-2:]
            if (values[b] - values[a]) * (i - b) > (y - values[b]) * (b - a):
                break
            hull.pop()
        hull.append(i)
    for a, b in zip(hull, hull[1:]):
        if a <= mean <= b:
            hi = (mean - a) / (b - a)
            return (1 - hi) * values[a] + hi * values[b], (a, b, hi)
    return F(values[0]), (0, 0, F(0))


def calibrate(modules, threshold, *, policy=False):
    """modules are (size, wrong-support cap); threshold is inclusive."""
    if not isinstance(threshold, int):
        raise ValueError("Threshold must be integral.")
    modules = [(b, F(q)) for b, q in modules]
    if any(not isinstance(b, int) or b <= 0 or not 0 <= q <= 1 for b, q in modules):
        raise ValueError("Expected positive sizes and probability caps in [0,1].")
    ends = [0, *accumulate(b for b, q in modules)]
    future = [F(s >= threshold) for s in range(ends[-1] + 1)]
    choices = [{} for _ in modules]
    for j in reversed(range(len(modules))):
        b, q = modules[j]
        new = []
        for s in range(ends[j] + 1):
            v, law = upper_chord(future[s : s + b + 1], b * q)
            new.append(v)
            if policy:
                choices[j][s] = law
        future = new
    return (future[0], choices) if policy else future[0]


def binomial(n, p, k):
    p = F(p)
    return sum(
        (comb(n, z) * p**z * (1 - p) ** (n - z) for z in range(max(0, k), n + 1)), F(0)
    )


def threshold_for_alpha(modules, alpha):
    """Smallest positive integral support gap with tail at most alpha."""
    modules = list(modules)
    alpha = F(alpha)
    if not 0 <= alpha <= 1:
        raise ValueError("Invalid significance level.")
    lo, hi = 1, 1 + sum(b for b, q in modules)
    while lo < hi:
        mid = (lo + hi) // 2
        if calibrate(modules, mid) <= alpha:
            hi = mid
        else:
            lo = mid + 1
    return lo


if __name__ == "__main__":
    for size in (1, 2, 3, 5, 10, 15, 30):
        blocks = [(size, F(1, 4))] * (30 // size)
        p = calibrate(blocks, 14)
        print(size, str(p), float(p), threshold_for_alpha(blocks, F(1, 20)))
