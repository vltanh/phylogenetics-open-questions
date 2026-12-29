"""Exact sequence likelihoods on layered MSci networks under a Jukes–Cantor clock.

A profile records how many sites have nonzero Fourier label on each sample
subset. Its complement has the same label because the total label is zero.
The continuation value is a sum of rational multiples of exponentials and
monomials in the inheritance probabilities and their complements.
"""

from __future__ import annotations

from collections import Counter, defaultdict
from collections.abc import Iterator
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product

from msci_model import Counts, Epoch, Locus, Mixture, Network

Profile = tuple[int, ...]
State = tuple[tuple[str, int], ...]
Expansion = dict[tuple[Counts, Q], Q]
Spectrum = dict[tuple[Q, Counts, Q], Q]


def column_profiles(column: tuple[str, ...]) -> dict[Profile, int]:
    """Sum character signs for the zero-total modes of a single site."""
    symbols = tuple("ACGT".index(x) for x in column)
    weights: Counter[Profile] = Counter()
    for modes in product(range(4), repeat=len(symbols) - 1):
        labels = [0]
        parity = 0
        for x, k in zip(symbols[:-1], modes, strict=True):
            parity ^= (x & k).bit_count() & 1
            labels += [old ^ k for old in labels]
        # The total label must vanish at the root.
        parity ^= (symbols[-1] & labels[-1]).bit_count() & 1
        weights[tuple(int(k != 0) for k in labels)] += 1 - 2 * parity
    return {key: weight for key, weight in weights.items() if weight}


def profiles(dna: tuple[str, ...]) -> dict[Profile, int]:
    """Convolve site profiles before integrating the shared genealogy."""
    zero = (0,) * (1 << (len(dna) - 1))
    weights = {zero: 1}
    tables = {}
    for col in zip(*dna, strict=True):
        if col not in tables:
            tables[col] = column_profiles(col)
        combined: Counter[Profile] = Counter()
        for p, a in weights.items():
            for q, b in tables[col].items():
                key = tuple(x + y for x, y in zip(p, q, strict=True))
                combined[key] += a * b
        weights = {key: w for key, w in combined.items() if w}
    return weights


def mergers(state: State, rates: dict[str, Q]) -> Iterator[tuple[State, Q]]:
    """Each unordered pair in a common population has rate 2/theta."""
    for i, j in combinations(range(len(state)), 2):
        pop, a = state[i]
        other, b = state[j]
        if pop != other:
            continue
        rest = [line for idx, line in enumerate(state) if idx != i and idx != j]
        rest.append((pop, a | b))
        yield tuple(sorted(rest)), rates[pop]


def routes(
    state: State, epoch: Epoch, pulse_count: int
) -> Iterator[tuple[State, Counts]]:
    """Enumerate labelled choices at a simultaneous boundary."""
    options = []
    for pop, mask in state:
        rule = epoch.parents[pop]
        left = (rule.left, mask, rule.pulse, 0)
        if rule.right is None:
            options.append((left,))
        else:
            options.append((left, (rule.right, mask, rule.pulse, 1)))
    for choices in product(*options):
        counts = [[0, 0] for _ in range(pulse_count)]
        parents = []
        for target, mask, h, side in choices:
            parents.append((target, mask))
            if h is not None:
                counts[h][side] += 1
        yield tuple(sorted(parents)), tuple((a, b) for a, b in counts)


def active_profile(network: Network, locus: Locus, profile: Profile) -> Expansion:
    """Integrate one attenuation profile over continuous time and all histories."""
    pulse_count = len(network.pulses)
    zero: Counts = ((0, 0),) * pulse_count
    full = (1 << len(locus.dna)) - 1
    per_edge = 4 * locus.mutation / 3

    def loss(state: State) -> Q:
        return per_edge * sum(profile[min(mask, full ^ mask)] for _, mask in state)

    @cache
    def root(state: State) -> Q:
        if len(state) == 1:
            return Q(1)
        terms = list(mergers(state, {network.root: network.root_rate}))
        total = loss(state) + sum(r for _, r in terms)
        return sum((r * root(child) for child, r in terms), Q(0)) / total

    @cache
    def enter(level: int, state: State) -> Expansion:
        if level == len(network.epochs):
            return {(zero, Q(0)): root(state)}
        duration = network.epochs[level].duration
        if not duration:
            return boundary(level, state)
        value = defaultdict(Q)
        for (rate, key, time), c in spectrum(level, state).items():
            value[key, time + rate * duration] += c
        return {key: c for key, c in value.items() if c}

    @cache
    def boundary(level: int, state: State) -> Expansion:
        value = defaultdict(Q)
        for parents, counts in routes(state, network.epochs[level], pulse_count):
            for (older, time), c in enter(level + 1, parents).items():
                combined = tuple(
                    (a + u, b + v) for (a, b), (u, v) in zip(counts, older, strict=True)
                )
                value[combined, time] += c
        return {key: c for key, c in value.items() if c}

    @cache
    def spectrum(level: int, state: State) -> Spectrum:
        """Terms (current rate, routing counts, older exposure) for a variable epoch."""
        epoch = network.epochs[level]
        terms = list(mergers(state, epoch.rates))
        total = loss(state) + sum(r for _, r in terms)
        value = defaultdict(Q)
        for (key, time), c in boundary(level, state).items():
            value[total, key, time] += c
        for child, pair_rate in terms:
            for (rate, key, time), c in spectrum(level, child).items():
                if rate >= total:
                    raise ArithmeticError(
                        "A merger must strictly reduce the current rate"
                    )
                factor = pair_rate * c / (total - rate)
                value[rate, key, time] += factor
                value[total, key, time] -= factor
        return {key: c for key, c in value.items() if c}

    state = tuple(sorted((pop, 1 << i) for i, pop in enumerate(locus.populations)))
    result = enter(0, state)
    # The next profile can have different rates on every state.
    for memo in (enter, boundary, spectrum, root):
        memo.cache_clear()
    return result


def likelihood(network: Network, locus: Locus) -> Expansion:
    """Return the exact coefficients before averaging the inheritance laws."""
    value = defaultdict(Q)
    normalizer = 4 ** (len(locus.dna) * len(locus.dna[0]))
    for profile, weight in profiles(locus.dna).items():
        for key, c in active_profile(network, locus, profile).items():
            value[key] += c * weight
    return {key: c / normalizer for key, c in sorted(value.items()) if c}


def integrate(
    terms: Expansion, law: Mixture, pulse: int | None = None, degree: int = 0
) -> dict[Q, Q]:
    """Integrate each distinct routing monomial once."""
    moments: dict[Counts, Q] = {}
    result = defaultdict(Q)
    for (counts, time), c in terms.items():
        if counts not in moments:
            moments[counts] = law.mixed(counts, pulse, degree)
        result[time] += c * moments[counts]
    return {time: c for time, c in result.items() if c}
