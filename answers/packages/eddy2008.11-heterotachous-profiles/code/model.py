"""Two block-specific rate profiles for synthetic binary observations."""
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import comb, fsum, log, log1p, sqrt


def divergence(p, q):
    return p * log(p / q) + (1 - p) * (log1p(-p) - log1p(-q))


def thresholds(slow, fast, background=F(1, 2)):
    mean = (slow + fast) / 2
    return (divergence(mean, background),
            (divergence(slow, background) + divergence(fast, background)) / 2)


def score_standard_deviations(slow, fast, background=F(1, 2)):
    def log_slope(p):
        return log(p * (1 - background) / (background * (1 - p)))
    mean = (slow + fast) / 2
    v1, v2 = slow * (1 - slow), fast * (1 - fast)
    return (sqrt((v1 + v2) / 2) * log_slope(mean),
            sqrt((v1 * log_slope(slow)**2 + v2 * log_slope(fast)**2) / 2))


def predict_from_training(blocks, ratio, clip=None):
    """Extrapolate using the symmetric two-state clock with known time ratio."""
    blocks = tuple(blocks)
    if not blocks or any(len(block) == 0 for block in blocks):
        raise ValueError("Training blocks must be nonempty")
    if clip is None:
        clip = F(1, 8 + 2 * min(map(len, blocks)))
    if not 0 <= clip < F(1, 4):
        raise ValueError("The clipping margin must lie in [0, 1/4)")
    p = sorted((F(sum(block), len(block)) for block in blocks), reverse=True)
    p = [min(1 - clip, max(F(1, 2) + clip, prob)) for prob in p]
    return tuple((1 + (2 * prob - 1) ** ratio) / 2 for prob in p)


def match_mass(p, n, k):
    return p**k * (1 - p)**(n - k)


def score_tables(half, slow, fast, background=F(1, 2)):
    """Compress exact score distributions by the pair of match counts."""
    mean = (slow + fast) / 2
    null = [match_mass(background, half, k) for k in range(half + 1)]
    one = [match_mass(slow, half, k) for k in range(half + 1)]
    two = [match_mass(fast, half, k) for k in range(half + 1)]
    pooled = [match_mass(mean, half, k) for k in range(half + 1)]
    combs = [comb(half, k) for k in range(half + 1)]
    tables = [{}, {}]
    for a in range(half + 1):
        for b in range(half + 1):
            q = null[a] * null[b]
            true = (one[a] * two[b] + two[a] * one[b]) / 2
            mult = combs[a] * combs[b]
            for table, alt in zip(tables, (pooled[a] * pooled[b], true), strict=True):
                key = alt / q
                mass = table.setdefault(key, [F(0), F(0)])
                mass[0] += mult * q
                mass[1] += mult * true
    return tuple(tables)


def tie_success(below, tie, null_windows):
    return (((below + tie)**(null_windows + 1) - below**(null_windows + 1))
            / ((null_windows + 1) * tie))


def exact_rank_probability(table, null_windows):
    below = F(0)
    out = F(0)
    for score in sorted(table):
        q, p = table[score]
        out += p * tie_success(below, q, null_windows)
        below += q
    return out


def decimal_rank_probability(table, null_windows, digits=100):
    """Numerically evaluate the exact count-threshold formula."""
    def dec(x):
        return Decimal(x.numerator) / Decimal(x.denominator)
    with localcontext() as ctx:
        ctx.prec = digits
        below = F(0)
        out = Decimal(0)
        for score in sorted(table):
            q, p = table[score]
            tied = ((dec(below + q)**(null_windows + 1) - dec(below)**(null_windows + 1))
                    / ((null_windows + 1) * dec(q)))
            out += dec(p) * tied
            below += q
        return out


def information_gap(half, slow, fast, background=F(1, 2)):
    pooled, mixture = score_tables(half, slow, fast, background)
    expected_mixture = fsum(float(h) * log(float(lr)) for lr, (_, h) in mixture.items())
    expected_pooled = fsum(float(h) * log(float(lr)) for lr, (_, h) in pooled.items())
    return expected_mixture, expected_pooled
