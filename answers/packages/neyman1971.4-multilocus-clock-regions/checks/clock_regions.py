"""Exact rational enclosure and feasibility on the labelled four-taxon charts."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations

PAIRS = tuple(combinations(range(4), 2))


def binomial_tail_at_least(n, count, probability, level):
    """Compare P[Binomial(n, probability) >= count] with level exactly."""
    successes = probability.numerator
    denominator = probability.denominator
    failures = denominator - successes
    if failures == 0:
        return True
    term = failures**n
    tail = term if count == 0 else 0
    for k in range(1, n + 1):
        term = term * (n + 1 - k) * successes // (k * failures)
        if k >= count:
            tail += term
    return tail * level.denominator >= denominator**n * level.numerator


def lower_confidence_bound(n, count, tail_level, bits=18):
    """Round the lower Clopper–Pearson endpoint down."""
    if count == 0:
        return Q(0)
    lower, upper = Q(0), Q(1)
    for _ in range(bits):
        middle = (lower + upper) / 2
        if binomial_tail_at_least(n, count, middle, tail_level):
            upper = middle
        else:
            lower = middle
    return lower


def match_interval(n, count, error):
    """Conservatively bracket the exact equal-tailed binomial interval."""
    if n < 1 or not 0 <= count <= n or not 0 < error < 1:
        raise ValueError("Expected n ≥ 1, 0 ≤ count ≤ n and 0 < error < 1")
    lower = lower_confidence_bound(n, count, error / 2)
    upper = 1 - lower_confidence_bound(n, n - count, error / 2)
    return lower, upper


def negative_log_between_half_and_one(x, terms=12):
    """Enclose -log(x) for 1/2 ≤ x ≤ 1 by a series with a tail bound."""
    z = (1 - x) / (1 + x)
    z_squared = z * z
    power = z
    partial = Q(0)
    for k in range(terms):
        partial += 2 * power / (2 * k + 1)
        power *= z_squared
    tail = 2 * power / ((2 * terms + 1) * (1 - z_squared))
    return partial, partial + tail


def negative_log_bounds(x):
    if not 0 < x <= 1:
        raise ValueError("Expected a normalized agreement in (0, 1]")
    doublings = 0
    while x < Q(1, 2):
        x *= 2
        doublings += 1
    lower, upper = negative_log_between_half_and_one(x)
    log2_lower, log2_upper = negative_log_between_half_and_one(Q(1, 2))
    return lower + doublings * log2_lower, upper + doublings * log2_upper


def distance_interval(alphabet, lower_match, upper_match):
    """Return None for an empty inverse, or (lower, optional upper)."""
    if alphabet < 2 or not 0 <= lower_match <= upper_match <= 1:
        raise ValueError("Expected a valid alphabet and match interval")
    baseline = Q(1, alphabet)
    if upper_match <= baseline:
        return None
    lower, _ = negative_log_bounds((upper_match - baseline) / (1 - baseline))
    upper = None
    if lower_match > baseline:
        _, upper = negative_log_bounds((lower_match - baseline) / (1 - baseline))
    return lower, upper


@dataclass(frozen=True)
class Chart:
    name: str
    pair_age: tuple
    caterpillar: bool


def quartet_charts():
    for outgroup in range(4):
        for next_lineage in range(4):
            if next_lineage == outgroup:
                continue
            pair_age = tuple(
                2 if outgroup in pair else 0 if next_lineage in pair else 1
                for pair in PAIRS
            )
            cherry = tuple(i for i in range(4) if i not in (outgroup, next_lineage))
            name = f"{outgroup}|{next_lineage}|{cherry[0]}{cherry[1]}"
            yield Chart(name, pair_age, True)
    for sister in range(1, 4):
        first_cherry = (0, sister)
        second_cherry = tuple(i for i in range(1, 4) if i != sister)
        pair_age = tuple(
            0 if pair == first_cherry else 1 if pair == second_cherry else 2
            for pair in PAIRS
        )
        yield Chart(f"0{sister}|{second_cherry[0]}{second_cherry[1]}", pair_age, False)


@dataclass(frozen=True)
class Inequality:
    """Represent coefficients · (u, v) ≤ bound, or < bound if strict."""

    coefficients: tuple
    bound: Q
    strict: bool = False


def linear_constraints(chart, molecules, positive_edges=False):
    """Build the paper's inequalities after setting the root age to one."""
    constraints = []

    def add(terms, bound=0, strict=False):
        coefficients = [Q(0), Q(0)]
        bound = Q(bound)
        for age_index, coefficient in terms:
            if age_index == 2:
                bound -= coefficient
            else:
                coefficients[age_index] += coefficient
        constraints.append(Inequality(tuple(coefficients), bound, strict))

    for age_index in (0, 1):
        add([(age_index, -1)], strict=positive_edges)
        add([(age_index, 1)], 1, strict=positive_edges)
    if chart.caterpillar:
        add([(1, 1), (0, -1)], strict=positive_edges)
    for intervals in molecules:
        for age_q, (lo_q, hi_q) in zip(chart.pair_age, intervals, strict=True):
            if lo_q > 0:
                add([(age_q, -1)], strict=True)
            if hi_q is None:
                continue
            if hi_q == 0:
                add([(age_q, 1)])
            for age_p, (lo_p, _) in zip(chart.pair_age, intervals, strict=True):
                add([(age_q, lo_p), (age_p, -hi_q)])
    return constraints


def summarize_constraints(constraints):
    """Keep only the tightest inequality in each direction."""
    tightest = {}
    for inequality in constraints:
        coefficients, bound, strict = (
            inequality.coefficients, inequality.bound, inequality.strict
        )
        first = next((abs(c) for c in coefficients if c), None)
        if first is None:
            if bound < 0 or (bound == 0 and strict):
                return [inequality]
            continue
        direction = tuple(c / first for c in coefficients)
        candidate = bound / first, not strict
        if direction not in tightest or candidate < tightest[direction]:
            tightest[direction] = candidate
    return [
        Inequality(direction, bound, not weak)
        for direction, (bound, weak) in tightest.items()
    ]


def eliminate(constraints, axis):
    """Fourier–Motzkin elimination, retaining strict comparisons."""
    retained, lower, upper = [], [], []
    for inequality in constraints:
        coefficient = inequality.coefficients[axis]
        if coefficient == 0:
            retained.append(inequality)
        elif coefficient < 0:
            lower.append(inequality)
        else:
            upper.append(inequality)
    for low in lower:
        low_scale = -low.coefficients[axis]
        for high in upper:
            high_scale = high.coefficients[axis]
            coefficients = tuple(
                x / low_scale + y / high_scale
                for x, y in zip(low.coefficients, high.coefficients, strict=True)
            )
            retained.append(Inequality(
                coefficients, low.bound / low_scale + high.bound / high_scale,
                low.strict or high.strict
            ))
    return summarize_constraints(retained)


def feasible(constraints):
    condensed = summarize_constraints(constraints)
    return not eliminate(eliminate(condensed, 0), 1)


def retained_charts(summaries, error=Q(1, 20), positive_edges=False):
    """Take (alphabet, site count, six pair counts) for each molecule."""
    summaries = list(summaries)
    if not summaries:
        raise ValueError("At least one molecule is required")
    per_pair_error = Q(error) / (len(summaries) * len(PAIRS))
    molecules = []
    for alphabet, sites, counts in summaries:
        if len(counts) != len(PAIRS):
            raise ValueError("Expected counts in the order 01, 02, 03, 12, 13, 23")
        distances = [
            distance_interval(alphabet, *match_interval(sites, count, per_pair_error))
            for count in counts
        ]
        if any(interval is None for interval in distances):
            return {}
        molecules.append(distances)

    result = {}
    for chart in quartet_charts():
        constraints = linear_constraints(chart, molecules, positive_edges)
        if feasible(constraints):
            result[chart.name] = constraints
    return result


def contains(constraints, ages):
    for inequality in constraints:
        value = sum(c * age for c, age in zip(inequality.coefficients, ages, strict=True))
        if value > inequality.bound or (value == inequality.bound and inequality.strict):
            return False
    return True
