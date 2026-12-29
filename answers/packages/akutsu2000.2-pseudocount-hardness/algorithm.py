"""Exact convex collapse for binary, uniform-background local alignments.

Every original row has the same number of independent copies.  The total
pseudocount mass is a nonnegative Fraction.  Integer products compare the
smoothed information scores exactly; no floating-point comparisons are used.
This implements the collapse step, not an optimizer for the hard problem.
"""
from fractions import Fraction
from math import prod


def _validate(rows, starts, width, alpha):
    if not rows or width < 1 or len(rows) != len(starts):
        raise ValueError("Require nonempty rows, matching groups, and positive width")
    if not isinstance(alpha, Fraction) or alpha < 0:
        raise ValueError("alpha must be a nonnegative Fraction")
    copies = len(starts[0])
    if copies < 1 or any(len(group) != copies for group in starts):
        raise ValueError("Every row must have the same positive number of copies")
    for row, group in zip(rows, starts):
        if set(row) - {"0", "1"} or len(row) < width:
            raise ValueError("Require binary rows of length at least width")
        if any(not isinstance(s, int) or not 0 <= s <= len(row) - width for s in group):
            raise ValueError("Every copy must choose a feasible substring start")


def score_key(rows, starts, width, alpha):
    """Comparable positive integer; arguments must already be validated."""
    total = sum(map(len, starts))
    numerator, denominator = alpha.numerator, alpha.denominator
    factors = []
    for j in range(width):
        ones = sum(row[s + j] == "1" for row, group in zip(rows, starts) for s in group)
        for count in (ones, total - ones):
            z = 2 * denominator * count + numerator
            factors.append(pow(z, z) if z else 1)
    return prod(factors)


def collapse_copies(rows, starts, width, alpha=Fraction(1)):
    """Return original-row starts and exact score-comparison certificates.

    `starts[i][c]` may differ across copies c of row i. The pseudocount mass
    remains alpha throughout the collapse on the replicated instance.
    To score returned original frequencies with the same dilution, use
    alpha / copies as their total pseudocount mass, or retain the replicated
    interpretation.  For the hardness reduction, evaluate their PURE IC.
    """
    _validate(rows, starts, width, alpha)
    current = [list(group) for group in starts]
    copies = len(current[0])
    initial_key = score_key(rows, current, width, alpha)
    evaluations = 0
    steps = []
    for i in range(len(rows)):
        before = score_key(rows, current, width, alpha)
        best_start = None
        best_key = -1
        old = current[i][:]
        for start in sorted(set(old)):
            current[i] = [start] * copies
            key = score_key(rows, current, width, alpha)
            evaluations += 1
            if key > best_key:
                best_key, best_start = key, start
        current[i] = [best_start] * copies
        if best_key < before:
            raise ArithmeticError("Convex-rounding certificate failed")
        steps.append({"row": i, "start": best_start,
                      "before_key": before, "after_key": best_key})
    final_key = score_key(rows, current, width, alpha)
    return {"starts": [group[0] for group in current],
            "copies": copies, "score_evaluations": evaluations,
            "initial_key": initial_key, "final_key": final_key,
            "steps": steps}
