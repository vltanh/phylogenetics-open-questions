"""Four-point contrast probabilities for abstract four-state quartet data."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import ceil, exp, expm1, factorial, fsum, prod, sqrt
from operator import index


def gaps(pattern):
    a, b, c, d = pattern
    true_sum = (a != b) + (c != d)
    return ((a != c) + (b != d) - true_sum,
            (a != d) + (b != c) - true_sum)


@cache
def histories(lineages=(1, 2, 4, 8)):
    if len(lineages) == 1:
        return ((),)
    return tuple(
        ((a, b),) + rest
        for a, b in combinations(lineages, 2)
        for rest in histories(tuple(sorted((set(lineages) - {a, b}) | {a | b})))
    )


@cache
def history_states(history):
    states = [(1, 2, 4, 8)]
    for a, b in history:
        states.append(tuple(sorted((set(states[-1]) - {a, b}) | {a | b})))
    return tuple(states)


def canonical_pattern(pattern):
    distinct = {}
    return tuple(distinct.setdefault(x, len(distinct)) for x in pattern)


@cache
def one_site_coefficients(history):
    """Integer numerator over 4^7, in two score and six attenuation variables."""
    edge_masks = sorted(set().union(*history_states(history)[:-1]))
    parent = {child: a | b for a, b in history for child in (a, b)}
    coefficients = defaultdict(int)
    for pattern in product(range(4), repeat=4):
        if canonical_pattern(pattern) != pattern:
            continue
        multiplicity = factorial(4) // factorial(4 - len(set(pattern)))
        z = gaps(pattern)
        for hidden in product(range(4), repeat=3):
            states = {**dict(zip((1, 2, 4, 8), pattern, strict=True)),
                      **{a | b: value for (a, b), value in zip(history, hidden, strict=True)}}
            slopes = [3 if states[e] == states[parent[e]] else -1 for e in edge_masks]
            for bits in product(range(2), repeat=6):
                coefficients[z + bits] += multiplicity * prod(
                    slope for bit, slope in zip(bits, slopes, strict=True) if bit
                )
    return {key: value for key, value in coefficients.items() if value}


def convolution(a, b):
    result = defaultdict(int)
    for u, p in a.items():
        for v, q in b.items():
            result[tuple(x + y for x, y in zip(u, v, strict=True))] += p * q
    return {key: value for key, value in result.items() if value}


def power(terms, exponent, dimension):
    exponent = index(exponent)
    if exponent < 0:
        raise ValueError("a generating-function exponent must be nonnegative")
    result = {(0,) * dimension: 1}
    while exponent:
        if exponent % 2:
            result = convolution(result, terms)
        exponent //= 2
        if exponent:
            terms = convolution(terms, terms)
    return result


def same_population(a, b, populations):
    return any((a | b) & block == (a | b) for block in populations)


def subgenerator(history, labels, mu, populations):
    states = history_states(history)
    edge_masks = sorted(set().union(*states[:-1]))
    powers = dict(zip(edge_masks, labels, strict=True))
    stay_rates = []
    advance = []
    for j, state in enumerate(states):
        total_merger_rate = sum(same_population(a, b, populations)
                                for a, b in combinations(state, 2))
        killing = mu * sum(powers.get(lineage, 0) for lineage in state)
        stay_rates.append(total_merger_rate + killing)
        advance.append(j < 3 and same_population(*history[j], populations))
    return stay_rates, advance


def finite_epoch(vector, duration, stay_rates, advance):
    """Double-precision uniformization, with short Poisson steps."""
    rate = max(stay_rates)
    if rate == 0 or duration == 0:
        return vector
    nsteps = max(1, ceil(rate * duration / 4))
    scale = rate * duration / nsteps
    if scale == 0:
        return vector
    for _ in range(nsteps):
        weight = exp(-scale)
        active = vector[:]
        updated = [weight * entry for entry in active]
        for step in range(1, 80):
            nxt = [0.0] * 4
            for j, value in enumerate(active):
                nxt[j] += (1 - stay_rates[j] / rate) * value
                if advance[j]:
                    nxt[j + 1] += value / rate
            active = nxt
            weight *= scale / step
            for j, value in enumerate(active):
                updated[j] += weight * value
            if step > scale and weight < 1e-19:
                break
        vector = updated
    return vector


def integrate_monomial(history, labels, mu, epochs):
    # An empty epoch list evaluates exactly for rational mu.
    vector = [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
    for duration, populations in epochs:
        rates, advance = subgenerator(history, labels, mu, populations)
        vector = finite_epoch(vector, duration, rates, advance)
    rates, _ = subgenerator(history, labels, mu, (15,))
    result = vector[3]
    tail = Fraction(1)
    for j in range(2, -1, -1):
        tail /= rates[j]
        result += vector[j] * tail
    return result


def locus_pgf(sites, mu, epochs=()):
    """Joint total-gap probabilities. Epochs list finite times and species populations.

    After the final listed epoch all remaining lineages are in one population.
    Each population block is encoded as a nonzero bit mask of the four taxa.
    """
    sites = index(sites)
    if sites < 0 or mu < 0:
        raise ValueError("site count and substitution rate must be nonnegative")
    epochs = tuple((duration, tuple(populations)) for duration, populations in epochs)
    result = defaultdict(int)
    denominator = 4 ** (7 * sites)
    for history in histories():
        weights = {}
        single_site = one_site_coefficients(history)
        polynomial = {(0,) * 8: 1}
        for _ in range(sites):
            polynomial = convolution(polynomial, single_site)
        for key, coefficient in polynomial.items():
            exponent = key[2:]
            if exponent not in weights:
                weights[exponent] = integrate_monomial(history, exponent, mu, epochs)
            result[key[:2]] += coefficient * weights[exponent] / denominator
    return dict(result)


def moments(pgf, sites=1):
    multipliers = [(Fraction(x, sites), Fraction(y, sites), p)
                   for (x, y), p in pgf.items()]
    mean_x = sum(x * p for x, y, p in multipliers)
    mean_y = sum(y * p for x, y, p in multipliers)
    var_x = sum(x * x * p for x, y, p in multipliers) - mean_x ** 2
    var_y = sum(y * y * p for x, y, p in multipliers) - mean_y ** 2
    cov_xy = sum(x * y * p for x, y, p in multipliers) - mean_x * mean_y
    return (mean_x, mean_y), (var_x, var_y, cov_xy)


def success_probability(pgf, loci, random_ties=False):
    totals = power(pgf, loci, 2)
    if random_ties:
        return sum(p * Fraction(1, 1 + (x == 0) + (y == 0))
                   for (x, y), p in totals.items() if x >= 0 and y >= 0)
    return sum(p for (x, y), p in totals.items() if x > 0 and y > 0)



def _expected_first_gap(mu, epochs):
    """Raw four-point mean from pair speciation times."""
    def path_length(a,b):
        time = 0
        for duration,populations in epochs:
            if same_population(a,b,populations):
                break
            time += duration
        return 2*time

    def attenuation_difference(a,b):
        if a <= b:
            return -exp(-mu*a)*expm1(-mu*(b-a))
        return exp(-mu*b)*expm1(-mu*(a-b))

    true_distances = sorted((path_length(1,2),path_length(4,8)))
    rival_distances = sorted((path_length(1,4),path_length(2,8)))
    gap = fsum(attenuation_difference(a,b)
               for a,b in zip(true_distances,rival_distances,strict=True))
    return .75*gap/(1+2*mu)

def signal_to_noise(loci, sites, mu, epochs=()):
    """Return the marginal gap SNR and correlation using only one- and two-site laws."""
    loci, sites = index(loci), index(sites)
    if loci < 1 or sites < 1 or mu <= 0:
        raise ValueError("the signal-to-noise ratio requires positive sample sizes and rate")
    epochs = tuple((duration, tuple(populations)) for duration, populations in epochs)
    _, single = moments(locus_pgf(1, mu, epochs))
    covariance = single
    if sites > 1:
        _, double = moments(locus_pgf(2, mu, epochs), 2)
        covariance = tuple((2 * b - a) + Fraction(2, sites) * (a - b)
                           for a, b in zip(single, double, strict=True))
    return (sqrt(loci)*_expected_first_gap(mu,epochs)/sqrt(covariance[0]),
            covariance[2]/covariance[0])
