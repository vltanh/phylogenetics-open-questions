"""Evaluate and sample ranked, timed genealogy laws for finite pulse models."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, product
from math import atanh, exp, expm1, fsum, inf, isclose, isfinite, log, log1p, sqrt
from random import Random


@dataclass(frozen=True)
class Boundary:
    time: float
    destinations: tuple[tuple[tuple[int, float], ...], ...]


@dataclass(frozen=True)
class PulseModel:
    initial: tuple[int, ...]
    rates: tuple[tuple[float, ...], ...]
    boundaries: tuple[Boundary, ...] = ()

    def __post_init__(self):
        if len(self.initial) < 2 or len(self.rates) != len(self.boundaries) + 1:
            raise ValueError("Need at least two samples and one rate row per epoch")
        if any(not row or any(rate <= 0 or not isfinite(rate) for rate in row)
               for row in self.rates):
            raise ValueError("Population rates must be finite and positive")
        if len(self.rates[-1]) != 1:
            raise ValueError("The final epoch must have one ancestral population")
        if any(type(pop) is not int or not 0 <= pop < len(self.rates[0]) for pop in self.initial):
            raise ValueError("Invalid initial population")
        previous = 0.0
        normalized = []
        for i, event in enumerate(self.boundaries):
            if not previous <= event.time < inf or len(event.destinations) != len(self.rates[i]):
                raise ValueError("Boundary dates and population dimensions must match")
            rows = []
            for row in event.destinations:
                if any(type(dest) is not int or not 0 <= dest < len(self.rates[i + 1])
                       or not 0 <= prob <= 1 for dest, prob in row):
                    raise ValueError("Invalid transfer probabilities")
                total = fsum(prob for _, prob in row)
                if not isclose(total, 1):
                    raise ValueError("Transfer probabilities must sum to one")
                rows.append(tuple((dest, prob / total) for dest, prob in row))
            normalized.append(Boundary(event.time, tuple(rows)))
            previous = event.time
        object.__setattr__(self, "boundaries", tuple(normalized))


def finite_value(value, quantity):
    if not isfinite(value):
        raise OverflowError(f"{quantity} exceeds floating-point range")
    return value


def holding(rates, populations):
    return finite_value(
        fsum(rates[pop] * (count * (count - 1) // 2)
             for pop, count in Counter(populations).items()),
        "Holding rate",
    )


def survival_loss(rates, populations, duration):
    if duration == 0:
        return 0.0
    return finite_value(duration * holding(rates, populations), "Log survival loss")


def logadd(a, b):
    if a == -inf:
        return b
    if b == -inf:
        return a
    upper, lower = max(a, b), min(a, b)
    return upper + log1p(exp(lower - upper))


def masks(count):
    return tuple(1 << i for i in range(count))


def log_density(model, genealogy):
    """Use triples (backward time, first clade mask, second clade mask)."""
    if len(genealogy) != len(model.initial) - 1:
        raise ValueError("Need one merge per internal genealogy vertex")
    lineages = masks(len(model.initial))
    states = {model.initial: 0.0}
    epoch, now = 0, 0.0
    for time, a, b in genealogy:
        if not isfinite(time) or time <= now or a == b or a not in lineages or b not in lineages:
            raise ValueError("Times must increase and merges must use two extant lineages")
        while epoch < len(model.boundaries) and model.boundaries[epoch].time <= time:
            event = model.boundaries[epoch]
            next_states = defaultdict(lambda: -inf)
            for assignment, weight in states.items():
                weight -= survival_loss(model.rates[epoch], assignment, event.time - now)
                for moves in product(*(event.destinations[pop] for pop in assignment)):
                    if any(prob == 0 for _, prob in moves):
                        continue
                    destination = tuple(pop for pop, _ in moves)
                    value = finite_value(weight + fsum(log(prob) for _, prob in moves),
                                         "Log genealogy density")
                    next_states[destination] = logadd(next_states[destination], value)
            states = next_states
            now = event.time
            epoch += 1
        first, second = lineages.index(a), lineages.index(b)
        remaining = tuple(i for i in range(len(lineages)) if i not in (first, second))
        next_states = defaultdict(lambda: -inf)
        for assignment, weight in states.items():
            pop = assignment[first]
            if pop == assignment[second]:
                rates = model.rates[epoch]
                destination = tuple(assignment[i] for i in remaining) + (pop,)
                value = finite_value(weight - survival_loss(rates, assignment, time - now)
                                     + log(rates[pop]), "Log genealogy density")
                next_states[destination] = logadd(next_states[destination], value)
        lineages = tuple(lineages[i] for i in remaining) + (a | b,)
        states = next_states
        now = time
    result = -inf
    for value in states.values():
        result = logadd(result, value)
    return result


def draw(model, rng):
    lineages = dict(zip(masks(len(model.initial)), model.initial, strict=True))
    genealogy = []
    epoch, now = 0, 0.0
    while len(lineages) > 1:
        rates = model.rates[epoch]
        pairs, weights = [], []
        for a, b in combinations(lineages, 2):
            if lineages[a] == lineages[b]:
                pairs.append((a, b))
                weights.append(rates[lineages[a]])
        total = finite_value(fsum(weights), "Total pair rate")
        event = model.boundaries[epoch] if epoch < len(model.boundaries) else None
        exponential = rng.expovariate(1.0) if total else inf
        if event is not None and (not total or exponential >= (event.time - now) * total):
            for clade, pop in lineages.items():
                pools, probs = zip(*event.destinations[pop])
                lineages[clade] = rng.choices(pools, probs)[0]
            now = event.time
            epoch += 1
            continue
        time = finite_value(now + exponential / total, "Sampled genealogy time")
        if time <= now or (event is not None and time >= event.time):
            raise ArithmeticError("Sampled coalescence time rounds to a boundary or previous event")
        now = time
        a, b = rng.choices(pairs, weights)[0]
        first, second = (a, b) if (a & -a) < (b & -b) else (b, a)
        genealogy.append((now, first, second))
        lineages[a | b] = lineages.pop(a)
        del lineages[b]
    return tuple(genealogy)


def estimators(first_log, second_log):
    """Return the squared Hellinger and Jensen–Shannon sample contributions."""
    if any(value != -inf and not isfinite(value) for value in (first_log, second_log)):
        raise ValueError("Log densities must be finite or negative infinity")
    if max(first_log, second_log) == -inf:
        raise ValueError("A sampled genealogy must have positive mixture density")
    log_ratio = min(first_log, second_log) - max(first_log, second_log)
    ratio = exp(log_ratio)
    imbalance = -expm1(log_ratio) / (1 + ratio)
    h = imbalance**2 / (1 + sqrt(1 - imbalance**2))
    if imbalance < 0.5:
        j = imbalance * atanh(imbalance) + log1p(-imbalance**2) / 2
    else:
        small = ratio / (1 + ratio)
        j = log(2) + (1 - small) * log1p(-small)
        if small:
            j += small * log(small)
    return h, j


def estimate(first, second, samples, rng=None):
    if len(first.initial) != len(second.initial) or type(samples) is not int or samples < 1:
        raise ValueError("Require common sample labels and at least one draw")
    if rng is None:
        rng = Random()
    h_sum, j_sum = 0.0, 0.0
    for _ in range(samples):
        model = first if rng.random() < 0.5 else second
        genealogy = draw(model, rng)
        h, j = estimators(log_density(first, genealogy), log_density(second, genealogy))
        h_sum += h
        j_sum += j
    return h_sum / samples, j_sum / samples


def two_species(split, rate):
    return PulseModel(
        (0, 1), ((rate, rate), (rate,)),
        (Boundary(split, (((0, 1.0),), ((0, 1.0),))),),
    )
