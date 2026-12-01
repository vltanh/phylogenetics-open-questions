"""Interior certificates and integer-scored affine-gap alignment examples."""

from fractions import Fraction
from itertools import combinations


def lattice_witness(rows, x_min, x_max, scale=1):
    """First point (x/scale,y/scale) strictly satisfying every ax+by<c.

    x_min and x_max inclusively bound the scaled integer x numerator. The
    polygon is assumed bounded. An empty result certifies no point in the range.
    """
    if scale <= 0:
        raise ValueError("Grid scale must be positive.")
    rows = list(rows)
    for x in range(x_min, x_max + 1):
        lower, upper = None, None
        for a, b, c in rows:
            slack = scale * c - 1 - a * x
            if b > 0:
                v = slack // b
                upper = v if upper is None else min(v, upper)
            elif b < 0:
                v = -(slack // -b)
                lower = v if lower is None else max(v, lower)
            elif slack < 0:
                break
        else:
            if lower is None or upper is None:
                raise ValueError("Provide inequalities for a bounded window.")
            if lower <= upper:
                return Fraction(x, scale), Fraction(lower, scale)
    return None


def mesh_witness(rows):
    """Return a rational interior point, uniform mesh size and a mesh point.

    Rows are the nonzero integer inequalities ax+by<=c of a full-dimensional
    bounded polygon. Strict feasibility is tested after rounding.
    """
    rows = list(rows)
    if not rows or any(not (a or b) for a, b, c in rows):
        raise ValueError("Expected nonzero bounding inequalities.")
    vertices = set()
    for (a, b, c), (d, e, f) in combinations(rows, 2):
        det = a * e - b * d
        if not det:
            continue
        x, y = Fraction(c * e - b * f, det), Fraction(a * f - c * d, det)
        if all(aa * x + bb * y <= cc for aa, bb, cc in rows):
            vertices.add((x, y))
    if len(vertices) < 3:
        raise ValueError("Expected a bounded two-dimensional polygon.")
    v1, v2, *tail = sorted(vertices)
    v3 = next(
        (
            v
            for v in tail
            if (v[0] - v1[0]) * (v2[1] - v1[1]) != (v[1] - v1[1]) * (v2[0] - v1[0])
        ),
        None,
    )
    if v3 is None:
        raise ValueError("Empty polygon interior.")
    from math import lcm

    coords = []
    for x, y in (v1, v2, v3):
        d = lcm(x.denominator, y.denominator)
        coords.append((int(x * d), int(y * d), d))
    q = sum(z for _, _, z in coords)
    center = (
        Fraction(sum(x for x, _, _ in coords), q),
        Fraction(sum(y for _, y, _ in coords), q),
    )
    B = max(max(abs(a), abs(b)) for a, b, _ in rows)
    scale = 6 * B**3 + 1
    witness = tuple(Fraction(round(scale * t), scale) for t in center)
    assert all(a * witness[0] + b * witness[1] < c for a, b, c in rows)
    return center, scale, witness


def guarded_strings(thresholds, guard_weight=None):
    """For each positive j, a pair of alternating words of length 2j+1."""
    thresholds = list(thresholds)
    if any(j < 1 or not isinstance(j, int) for j in thresholds):
        raise ValueError("Thresholds must be positive integers.")
    left = ["#"]
    right = ["#"]
    for j in thresholds:
        left.extend(("AB" * j + "A", "#"))
        right.extend(("BA" * j + "B", "#"))
    total = sum(2 * j + 1 for j in thresholds)
    weight = total + 1 if guard_weight is None else guard_weight
    if weight <= total:
        raise ValueError("Guard weight must exceed the total ordinary positions.")
    return "".join(left), "".join(right), weight


def envelope(thresholds, guard_weight, extension, opening):
    return (len(thresholds) + 1) * guard_weight + sum(
        max(0, 2 * (j - extension - opening)) for j in thresholds
    )


def gap_dp(left, right, guard_weight, extension, opening, free_ends=False):
    """Independent global alignment recurrence with a charge per gap column and per run."""
    if min(extension, opening) < 0:
        raise ValueError("Expected nonnegative gap penalties.")
    # Scale rational penalties once so that every inner operation is integral.
    from math import lcm

    extension, opening = map(Fraction, (extension, opening))
    scale = lcm(extension.denominator, opening.denominator)
    ext = int(extension * scale)
    start = ext + int(opening * scale)
    n, m = len(left), len(right)
    impossible = -(2 * (n + m) + 3) * (1 + start + guard_weight * scale)
    previous = [(impossible, impossible, impossible)] * (m + 1)
    previous[0] = (0, impossible, impossible)
    for j in range(1, m + 1):
        previous[j] = (
            impossible,
            impossible,
            0 if free_ends else -start - (j - 1) * ext,
        )
    last_column = max(previous[-1])
    for i in range(1, n + 1):
        current = [(impossible, 0 if free_ends else -start - (i - 1) * ext, impossible)]
        for j in range(1, m + 1):
            diag = max(previous[j - 1])
            l, r = left[i - 1], right[j - 1]
            w = guard_weight if l == r == "#" else int(l == r)
            a, b, c = previous[j]
            x, y, z = current[-1]
            current.append(
                (
                    diag + w * scale,
                    max(a - start, b - ext, c - start),
                    max(x - start, y - start, z - ext),
                )
            )
        previous = current
        last_column = max(last_column, max(current[-1]))
    optimum = (
        max(last_column, max(map(max, previous))) if free_ends else max(previous[-1])
    )
    return Fraction(optimum, scale)


def strip_counts(chosen):
    """Counts cells and missed interiors between consecutive integer thresholds."""
    levels = sorted(set(chosen))
    return max(0, len(levels) - 1), sum(b == a + 1 for a, b in zip(levels, levels[1:]))


def line_residue(a, b, c):
    """Whether the complete tie line has an integer point (before clipping)."""
    from math import gcd

    if a == b == 0:
        raise ValueError("Expected a genuine line.")
    return c % gcd(a, b) == 0


def unit_guarded_strings(thresholds):
    """A fixed four-symbol identity matrix realizes the same integer breakpoints.

    Return left, right and the total guard reward. All four letters have unit
    match score and every mismatch has zero score. Penalties are nonnegative.
    """
    levels = tuple(thresholds)
    if any(not isinstance(j, int) or j < 1 for j in levels):
        raise ValueError("Thresholds must be positive integers.")
    ordinary = sum(2 * j + 1 for j in levels)
    guard = ("C" * ordinary + "D") * (ordinary + 1)
    left = [guard]
    right = [guard]
    for j in levels:
        left.extend(("AB" * j + "A", guard))
        right.extend(("BA" * j + "B", guard))
    return "".join(left), "".join(right), (len(levels) + 1) * len(guard)


def miss_distribution(M, p):
    """Probability mass on (all cells in the box, missed cells), using the two-state recurrence."""
    from collections import defaultdict

    p = Fraction(p)
    if M < 2 or not 0 <= p <= 1:
        raise ValueError("Expected M >= 2 and 0 <= p <= 1.")
    mass = {(1, 1, 0): Fraction(1)}
    for _ in range(M - 1):
        updated = defaultdict(Fraction)
        for (last, c, z), w in mass.items():
            if p < 1:
                updated[0, c, z] += w * (1 - p)
            if p > 0:
                updated[1, c + 1, z + last] += w * p
        mass = updated
    full = defaultdict(Fraction)
    for (last, c, z), w in mass.items():
        full[c + 2, z + last] += w
    return dict(full)
