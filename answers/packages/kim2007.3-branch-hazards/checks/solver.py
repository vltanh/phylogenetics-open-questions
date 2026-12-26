"""Certified scalar rate fitting for annotated Indelign branch widgets."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import comb, inf


@dataclass(frozen=True)
class Trials:
    time: F
    successes: int
    failures: int

    def __post_init__(self):
        if self.time < 0 or self.successes < 0 or self.failures < 0:
            raise ValueError("Times and counts must be nonnegative")


@dataclass(frozen=True)
class Widget:
    inserted: int
    action: str
    consumed: int


@dataclass(frozen=True)
class RateBracket:
    kind: str
    low: F | None
    high: F | None


def annotated_trials(time, parent_length, widgets):
    """Count the insertion and deletion decisions at visited widgets."""
    if not widgets or widgets[-1].action != "end":
        raise ValueError("The branch must end at its terminal insertion widget")
    for widget in widgets[:-1]:
        if (widget.action == "match" and widget.consumed == 1
                or widget.action == "delete" and widget.consumed > 0):
            continue
        raise ValueError("Nonterminal widgets must consume valid parent positions")
    if (widgets[-1].consumed != 0 or any(w.inserted < 0 for w in widgets)
            or sum(w.consumed for w in widgets) != parent_length):
        raise ValueError("Invalid parent consumption or insertion length")
    insert = sum(w.inserted > 0 for w in widgets)
    delete = sum(w.action == "delete" for w in widgets[:-1])
    return (Trials(F(time), insert, len(widgets) - insert),
            Trials(F(time), delete, len(widgets) - 1 - delete))


def exposure(rows):
    successes = sum(row.successes for row in rows if row.time > 0)
    failure_time = sum(row.time * row.failures for row in rows)
    total_time = sum(row.time * (row.successes + row.failures) for row in rows)
    return successes, failure_time, total_time


def exp_bounds(x, terms):
    """Enclose e^x for nonnegative rational x by range reduction and Taylor sums."""
    x = F(x)
    if x < 0 or terms < 1:
        raise ValueError("The argument must be nonnegative and the Taylor order positive")
    reductions = 0
    while x > 1:
        x /= 2
        reductions += 1
    low = term = F(1)
    for k in range(1, terms + 1):
        term *= x / k
        low += term
    upper = low + (term * x / (terms + 1)) / (1 - x / (terms + 2))
    for _ in range(reductions):
        low, upper = low ** 2, upper ** 2
    return low, upper


def score_bounds(rows, rate, terms):
    """Enclose the derivative of the completed-history log likelihood."""
    if rate <= 0:
        raise ValueError("A positive finite rate is required")
    _, failure_time, _ = exposure(rows)
    low = high = -F(failure_time)
    for row in rows:
        if row.time == 0 or row.successes == 0:
            continue
        x = rate * row.time
        numerator = F(row.time) * row.successes
        if x >= terms:
            # Since e > 2, e^x exceeds 2^terms.
            high += numerator / (2 ** terms - 1)
            continue
        exp_lo, exp_hi = exp_bounds(x, terms)
        low += numerator / (exp_hi - 1)
        high += numerator / (exp_lo - 1)
    return low, high


def fit(rows, tolerance=F(1, 10**9)):
    """Fit one hazard, with a certified bracket or a boundary classification."""
    rows = tuple(rows)
    if tolerance <= 0:
        raise ValueError("The requested bracket width must be positive")
    if any(row.time == 0 and row.successes for row in rows):
        return RateBracket("impossible", None, None)
    successes, failure_time, total_time = exposure(rows)
    if successes == 0:
        kind = "zero" if failure_time else "flat"
        return RateBracket(kind, F(0), F(0) if failure_time else None)
    if failure_time == 0:
        return RateBracket("infinity", None, None)
    low, high = F(successes, total_time), F(successes, failure_time)
    while high - low > tolerance:
        first = (2 * low + high) / 3
        second = (low + 2 * high) / 3
        terms = 8
        while True:
            probes = tuple((x, score_bounds(rows, x, terms)) for x in (first, second))
            lower = max((x for x, (a, _) in probes if a > 0), default=low)
            upper = min((x for x, (_, b) in probes if b < 0), default=high)
            if lower > low or upper < high:
                low, high = lower, upper
                break
            terms *= 2
    return RateBracket("interior", low, high)


def monotone_step(rows, old, tolerance=F(1, 10**9)):
    """A new rate with a certified nondecreasing conditional likelihood."""
    if old < 0:
        raise ValueError("The incumbent rate must be nonnegative")
    bracket = fit(rows, tolerance)
    if bracket.kind == "impossible":
        raise ValueError("A positive event was reported on a zero-time branch")
    if bracket.kind == "flat":
        return old
    if bracket.kind == "infinity":
        return inf
    if old < bracket.low:
        return bracket.low
    if old > bracket.high:
        return bracket.high
    return old


def pure_insert_kernel(before, after, survival):
    if after < before:
        return F(0)
    return F(comb(after, before)) * survival ** (before + 1) * (
        1 - survival) ** (after - before)


def pure_delete_kernel(before, after, survival):
    if after > before:
        return F(0)
    return F(comb(before, after)) * survival ** after * (1 - survival) ** (before - after)
