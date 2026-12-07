"""Exact-rational reference sampler for a normalized match/delete profile."""

from dataclasses import dataclass
from fractions import Fraction
from random import Random


DELETE = 0
MATCH = 1


@dataclass(frozen=True)
class Profile:
    # Indexed by column, previous state, then chosen state.
    transitions: tuple
    emissions: tuple

    def edge(self, word, i, j, previous, chosen):
        weight = self.transitions[i][previous][chosen]
        if chosen == MATCH:
            weight *= self.emissions[i].get(word[j], Fraction(0))
        return weight


class ExactUniform:
    """Refine one uniform variate by drawing independent fair bits."""

    def __init__(self, rng):
        self.numerator = 0
        self.denominator = 1
        self.rng = rng

    def below(self, probability):
        while True:
            if Fraction(self.numerator + 1, self.denominator) <= probability:
                return True
            if Fraction(self.numerator, self.denominator) >= probability:
                return False
            self.numerator = 2 * self.numerator + self.rng.getrandbits(1)
            self.denominator *= 2


def weighted_choice(options, rng):
    total = sum(weight for _, weight in options)
    if total <= 0:
        raise ValueError("A traceback choice has no probability mass.")
    u = ExactUniform(rng)
    cumulative = Fraction(0)
    for choice, weight in options:
        cumulative += weight
        if u.below(cumulative / total):
            return choice
    raise AssertionError("Normalized choices must exhaust a uniform draw.")


def count_band(guide):
    rows = [{(0, DELETE), (0, MATCH)}]
    j = 0
    for state in guide:
        j += state
        rows.append({(j, DELETE), (j, MATCH)})
    return rows


def forward(model, word, band, *, full=False):
    """Return inside-only or full flagged tables, and the first-exit bound."""
    if len(band) != len(model.transitions) + 1 or (0, MATCH) not in band[0]:
        raise ValueError("The band must cover every layer and contain the start.")
    rows = [{(0, MATCH, False): Fraction(1)}]
    first_exit = Fraction(0)
    n = len(word)
    for i in range(len(model.transitions)):
        current = {}
        for (j, previous, escaped), weight in rows[-1].items():
            for chosen in (DELETE, MATCH):
                end = j + chosen
                if end > n:
                    continue
                step = weight * model.edge(word, i, j, previous, chosen)
                if not step:
                    continue
                outside = (end, chosen) not in band[i + 1]
                if outside and not full:
                    first_exit += step
                    continue
                state = (end, chosen, escaped or outside)
                current[state] = current.get(state, Fraction(0)) + step
        rows.append(current)
    return rows, first_exit


def terminal_mass(rows, word, escaped):
    n = len(word)
    return sum(rows[-1].get((n, state, escaped), Fraction(0)) for state in (DELETE, MATCH))


def traceback(model, word, band, rows, escaped, rng):
    n = len(word)
    j, chosen, escaped = weighted_choice([
        ((n, state, escaped), rows[-1].get((n, state, escaped), Fraction(0)))
        for state in (DELETE, MATCH)
    ], rng)
    reverse_path = []
    M = len(rows) - 1
    for i in reversed(range(M)):
        reverse_path.append(chosen)
        before = j - chosen
        outside = (j, chosen) not in band[i + 1]
        options = []
        for a in (DELETE, MATCH):
            edge = model.edge(word, i, before, a, chosen)
            for old_flag in (False, True):
                if (old_flag or outside) == escaped:
                    options.append(((before, a, old_flag), rows[i].get((before, a, old_flag), Fraction(0)) * edge))
        j, chosen, escaped = weighted_choice(options, rng)
    return tuple(reversed(reverse_path))


def sample(model, word, band, rng):
    rows, bound = forward(model, word, band)
    inside = terminal_mass(rows, word, False)
    threshold = inside / (inside + bound) if inside > 0 else Fraction(0)
    uniform = ExactUniform(rng)
    if uniform.below(threshold):
        return traceback(model, word, band, rows, False, rng), False
    full_rows, _ = forward(model, word, band, full=True)
    total = terminal_mass(full_rows, word, False) + terminal_mass(full_rows, word, True)
    if total <= 0:
        raise ValueError("The observed word has zero probability under the profile.")
    if uniform.below(inside / total):
        return traceback(model, word, band, rows, False, rng), True
    return traceback(model, word, band, full_rows, True, rng), True


def sister_profile(guide, epsilon):
    """Two leaves with a positive stationary uniform two-symbol mixture family."""
    transitions = []
    emissions = []
    previous = MATCH
    for state in guide:
        conditional = [Fraction(1, 2), Fraction(1, 2)]
        conditional[state] = 1 - epsilon
        conditional[1 - state] = epsilon
        rows = [(Fraction(1, 2), Fraction(1, 2))] * 2
        rows[previous] = tuple(conditional)
        transitions.append(tuple(rows))
        a = 1 - epsilon if state == MATCH else Fraction(1, 2)
        emissions.append({"A": a, "B": 1 - a})
        previous = state
    return Profile(tuple(transitions), tuple(emissions))
