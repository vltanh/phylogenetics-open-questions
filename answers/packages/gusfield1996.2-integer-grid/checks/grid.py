"""Interior certificates and integer-scored affine-gap alignment examples."""

from fractions import Fraction
from itertools import combinations


def lattice_witness(rows, x_min, x_max, scale=1):
    """First point (x/scale,y/scale) strictly satisfying every ax+by<c.

    x_min and x_max inclusively bound the scaled integer x numerator. The
    polygon is assumed bounded. An empty result certifies no point in the range.
    """
    if type(scale) is not int or scale <= 0:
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
    if any(j < 1 or type(j) is not int for j in thresholds):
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


# PAM250 with eight added to each substitution score.
PAM = {
    a: dict(zip("AWCY", scores))
    for a, scores in zip(
        "AWCY", ((10, 2, 6, 5), (2, 25, 0, 8), (6, 0, 20, 8), (5, 8, 8, 18))
    )
}


def pam_strings(levels):
    """Build the PAM inputs and return the reward for their aligned delimiters."""
    levels = tuple(levels)
    if any(type(j) is not int or j < 1 for j in levels):
        raise ValueError("Expected positive integer levels.")
    width = 62 * sum(levels)
    guard = ("C" * width + "Y") * (width + 1)
    left = [guard]
    right = [guard]
    for j in levels:
        left.extend(("A" * (5 * j) + "W" * j, guard))
        right.extend(("W" * j + "A" * (5 * j), guard))
    credit = (len(levels) + 1) * (width + 1) * (20 * width + 18)
    return "".join(left), "".join(right), credit


def gap_dp(left, right, guard_weight, extension, opening, free_ends=False,
           *, scores=None, band=None):
    """Maximize over alignment paths within the optional row displacement bound."""
    from math import lcm

    if min(extension, opening) < 0:
        raise ValueError("Expected nonnegative gap penalties.")
    extension, opening = map(Fraction, (extension, opening))
    scale = lcm(extension.denominator, opening.denominator)
    ext = int(extension * scale)
    start = ext + int(opening * scale)
    n, m = len(left), len(right)
    if band is None:
        band = max(n, m)
    if type(band) is not int or band < abs(n - m):
        raise ValueError("The band must contain the final endpoint.")
    absent = (float("-inf"),) * 3
    previous = {}
    best = 0
    for i in range(n + 1):
        current = {}
        for j in range(max(0, i - band), min(m, i + band) + 1):
            if i == j == 0:
                current[0] = (0, *absent[1:])
                continue
            diag = absent[0]
            if i and j:
                a, b = left[i - 1], right[j - 1]
                if scores is None:
                    weight = guard_weight if a == b == "#" else int(a == b)
                else:
                    weight = scores[a][b]
                prev = max(previous.get(j - 1, absent))
                if free_ends:
                    prev = max(0, prev)
                diag = prev + weight * scale
                best = max(best, diag)
            a, b, c = previous.get(j, absent)
            x, y, z = current.get(j - 1, absent)
            current[j] = (
                diag,
                max(a - start, b - ext, c - start),
                max(x - start, y - start, z - ext),
            )
        previous = current
    return Fraction(best if free_ends else max(previous[m]), scale)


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
    if any(type(j) is not int or j < 1 for j in levels):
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
    if type(M) is not int or M < 2 or not 0 <= p <= 1:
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
