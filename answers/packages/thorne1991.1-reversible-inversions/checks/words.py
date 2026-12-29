"""Exact finite likelihood bounds for a synthetic word model."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import prod

Q = Fraction


@dataclass(frozen=True)
class ToyModel:
    letter_mass: tuple
    flip: tuple
    length_decay: Fraction
    deletion: Fraction
    deletion_decay: Fraction
    inversion: Fraction
    inversion_decay: Fraction
    substitution: Fraction

    def __post_init__(self):
        object.__setattr__(self, "letter_mass", tuple(map(Q, self.letter_mass)))
        object.__setattr__(self, "flip", tuple(self.flip))
        for field in ("length_decay", "deletion", "deletion_decay", "inversion", "inversion_decay", "substitution"):
            object.__setattr__(self, field, Q(getattr(self, field)))
        alphabet = range(len(self.letter_mass))
        if not self.letter_mass or min(self.letter_mass) <= 0 or sum(self.letter_mass) != 1:
            raise ValueError("expected positive letter masses summing to one")
        if sorted(self.flip) != list(alphabet) or any(self.flip[self.flip[i]] != i for i in alphabet):
            raise ValueError("expected an involutive alphabet permutation")
        if not 0 < self.length_decay < 1:
            raise ValueError("expected a length parameter strictly between zero and one")
        if not all(0 <= x < 1 for x in (self.deletion_decay, self.inversion_decay)):
            raise ValueError("expected geometric decay parameters in [0,1)")
        if min(self.deletion, self.inversion, self.substitution) < 0:
            raise ValueError("expected nonnegative rates")

    def mass(self, state):
        return ((1 - self.length_decay) * self.length_decay ** len(state)
                * prod(self.letter_mass[a] for a, _ in state))

    def deleted(self, length):
        return self.deletion * self.deletion_decay ** (length - 1)

    def inserted(self, length):
        return self.length_decay ** length * self.deleted(length)

    def insertion_tail(self, after):
        return self.inserted(after + 1) / (1 - self.length_decay * self.deletion_decay)


def symbols(state):
    return tuple(letter for letter, _ in state)


def make_word(letters, *, marked=False):
    return tuple((letter, i if marked else 0) for i, letter in enumerate(letters, start=1))


def repeated_near(letters, index):
    return any(letters[i] == letters[i + 1] for i in (index - 1, index)
               if 0 <= i < len(letters) - 1)


def local_rates(model, state, cutoff):
    """Return in-box off-diagonal rates and the rate of killing at the boundary."""
    n = len(state)
    if n > cutoff:
        raise ValueError("initial word exceeds cutoff")
    alphabet = range(len(model.letter_mass))
    rates = defaultdict(Fraction)

    def add(target, rate):
        if target != state and rate:
            rates[target] += rate

    for length in range(1, cutoff - n + 1):
        rate = model.inserted(length)
        if rate == 0:
            continue
        for block in product(alphabet, repeat=length):
            weighted = rate * prod(model.letter_mass[a] for a in block)
            tagged = make_word(block)
            for i in range(n + 1):
                add(state[:i] + tagged + state[i:], weighted)

    current_mass = model.mass(state)
    for length in range(1, n + 1):
        for i in range(n - length + 1):
            j = i + length
            add(state[:i] + state[j:], model.deleted(length))
            middle = tuple((model.flip[a], -tag) for a, tag in reversed(state[i:j]))
            inverted = state[:i] + middle + state[j:]
            raw = model.inversion * model.inversion_decay ** (length - 1)
            add(inverted, raw * min(1, model.mass(inverted) / current_mass))

    current = symbols(state)
    for i, (a, tag) in enumerate(state):
        for b in alphabet:
            if b == a:
                continue
            target = state[:i] + ((b, tag),) + state[i + 1:]
            context = 2 if repeated_near(current, i) or repeated_near(symbols(target), i) else 1
            position = 1 if i % 2 == 0 else 2
            add(target, model.substitution * model.letter_mass[b] * position * context)

    kill = (n + 1) * model.insertion_tail(cutoff - n)
    return dict(rates), kill


def finite_rows(model, initial, cutoff):
    rows = {}
    pending = [initial]
    discovered = {initial}
    for state in pending:
        rates, kill = local_rates(model, state, cutoff)
        rows[state] = (rates, kill)
        for target in rates:
            if target not in discovered:
                discovered.add(target)
                pending.append(target)
    return rows


def probability_bounds(rows, initial, event, time, order):
    """Return rational lower and upper bounds using in-box trajectory mass."""
    time = Q(time)
    if time < 0 or order < 0:
        raise ValueError("expected nonnegative time and truncation order")
    out = {state: sum(rates.values(), kill) for state, (rates, kill) in rows.items()}
    omega = max(Q(1), max(out.values()))
    z = omega * time
    ratio = z / (order + 2)
    if ratio >= 1:
        raise ValueError("increase the series order so that omega*time < order+2")

    row = {initial: Q(1)}
    term = Q(1)
    normalizer = match = complement = Q(0)
    for r in range(order + 1):
        normalizer += term
        accepted = sum(mass for state, mass in row.items() if event(state))
        match += term * accepted
        complement += term * (sum(row.values()) - accepted)
        if r == order:
            break
        term *= z / (r + 1)
        next_row = defaultdict(Fraction)
        for state, mass in row.items():
            next_row[state] += mass * (1 - out[state] / omega)
            for target, rate in rows[state][0].items():
                next_row[target] += mass * rate / omega
        row = next_row

    normalizer += term * z / (order + 1) / (1 - ratio)
    return match / normalizer, 1 - complement / normalizer


def endpoint_bounds(model, initial, event, time, cutoff, order):
    rows = finite_rows(model, initial, cutoff)
    low, high = probability_bounds(rows, initial, event, time, order)
    # Report the initial-weighted likelihood interval of the endpoint event.
    weight = model.mass(initial)
    return low * weight, high * weight
