"""Nonclock JC mismatch moments via coalescent partitions."""

from dataclasses import dataclass
from functools import cache
from itertools import combinations
from math import isfinite
from typing import NamedTuple

import numpy as np
from scipy.linalg import expm


@dataclass(frozen=True)
class Epoch:
    duration: float
    population: tuple[int, ...]
    coalescence: tuple[float, ...]
    decay: tuple[float, ...]


@dataclass(frozen=True)
class Model:
    taxa: int
    epochs: tuple[Epoch, ...]
    root_coalescence: float
    root_decay: float

    def __post_init__(self):
        if self.taxa < 2:
            raise ValueError("at least two sampled taxa are required")
        if not all(isfinite(x) for x in (self.root_coalescence, self.root_decay)):
            raise ValueError("root rates must be finite")
        if self.root_coalescence <= 0 or self.root_decay < 0:
            raise ValueError("root coalescence must be positive and root decay nonnegative")
        previous = tuple(range(self.taxa))
        for epoch in self.epochs:
            if not isfinite(epoch.duration) or epoch.duration < 0:
                raise ValueError("invalid epoch duration")
            if len(epoch.population) != self.taxa:
                raise ValueError("one population label per sampled taxon is required")
            if len(epoch.coalescence) != len(epoch.decay):
                raise ValueError("both rates are required for each population")
            if any(p < 0 or p >= len(epoch.decay) for p in epoch.population):
                raise ValueError("invalid population index")
            if any(not isfinite(r) or r < 0 for r in epoch.coalescence + epoch.decay):
                raise ValueError("epoch rates must be finite and nonnegative")
            parent = {}
            for younger, older in zip(previous, epoch.population):
                if parent.setdefault(younger, older) != older:
                    raise ValueError("populations may merge backward in time and cannot split")
            previous = epoch.population


class Components(NamedTuple):
    coalescent: float
    substitutional: float

    def total(self, loci: int, sites: int) -> float:
        if loci < 1 or sites < 1:
            raise ValueError("positive locus and site counts are required")
        return (self.coalescent + self.substitutional / sites) / loci


def merged(groups, i, j):
    return tuple(sorted(
        [group for k, group in enumerate(groups) if k not in (i, j)]
        + [groups[i] | groups[j]]
    ))


@cache
def partitions(n):
    groups = tuple(1 << i for i in range(n))
    levels = [{groups}]
    for k in range(n, 1, -1):
        levels.append({
            merged(state, i, j)
            for state in levels[-1]
            for i, j in combinations(range(k), 2)
        })
    return tuple(state for level in reversed(levels) for state in sorted(level))


@cache
def transitions(n):
    states = partitions(n)
    index = {state: i for i, state in enumerate(states)}
    moves = [
        [(a, b, index[merged(state, a, b)]) for a, b in combinations(range(len(state)), 2)]
        for state in states
    ]
    return states, moves


def leaves(mask):
    return tuple(i for i in range(mask.bit_length()) if mask & (1 << i))


def moment(model, taxa, marks):
    """E exp(-integral of decay rate over lineages with nonzero site characters).

    Each tuple in marks gives one site's characters, on the selected taxa in order.
    Characters use bitwise xor for the group of order four.
    """
    n = len(taxa)
    if not 1 <= n <= 4 or len(set(taxa)) != n or any(t not in range(model.taxa) for t in taxa):
        raise ValueError("expected one to four distinct sampled taxon indices")
    if any(len(site) != n or any(g not in range(4) for g in site) for site in marks):
        raise ValueError("invalid character marks")

    states, moves = transitions(n)
    active = []
    for block in range(1 << n):
        count = 0
        for site in marks:
            mark = 0
            for i in leaves(block):
                mark ^= site[i]
            count += bool(mark)
        active.append(count)
    if active[-1]:
        raise ValueError("each site's characters must sum to zero")

    def root_value(state, state_moves, values):
        if not state_moves:
            return 1.
        coal = model.root_coalescence
        reward = sum(active[b] for b in state) * model.root_decay
        return sum(coal * values[j] for _, _, j in state_moves) / (coal * len(state_moves) + reward)

    values = np.zeros(len(states))
    for i, (state, state_moves) in enumerate(zip(states, moves)):
        values[i] = root_value(state, state_moves, values)

    for epoch in reversed(model.epochs):
        populations = [epoch.population[t] for t in taxa]
        by_block = [
            {populations[i] for i in leaves(block)} for block in range(1 << n)
        ]
        generator = np.zeros((len(states), len(states)))
        for i, (state, state_moves) in enumerate(zip(states, moves)):
            if any(len(by_block[b]) != 1 for b in state):
                continue
            pop = [next(iter(by_block[b])) for b in state]
            for a, b, j in state_moves:
                if pop[a] == pop[b]:
                    generator[i, j] += epoch.coalescence[pop[a]]
            reward = sum(active[b] * epoch.decay[p] for b, p in zip(state, pop))
            generator[i, i] = -sum(generator[i]) - reward
        values = expm(epoch.duration * generator) @ values
    # The order of states is from one block to n blocks.
    return float(values[-1])


def pair_mark(taxa, pair, character):
    return tuple(character if x in pair else 0 for x in taxa)


def pair_mean(model, pair):
    a, b = pair
    if a == b:
        return 0.
    return .75 * (1. - moment(model, pair, ((1, 1),)))


def covariance_entry(model, first, second):
    a, b = first
    c, d = second
    if a == b or c == d:
        return Components(0., 0.)
    taxa = tuple(sorted(set(first + second)))
    first_mark = pair_mark(taxa, first, 1)
    second_mark = pair_mark(taxa, second, 1)
    second_other = pair_mark(taxa, second, 2)

    def combined(mark):
        return tuple(x ^ y for x, y in zip(first_mark, mark))

    both_sites = moment(model, taxa, (first_mark, second_mark))
    same_character = moment(model, taxa, (combined(second_mark),))
    different_characters = moment(model, taxa, (combined(second_other),))
    first_value = moment(model, first, ((1, 1),))
    second_value = moment(model, second, ((1, 1),))
    return Components(
        9. * (both_sites - first_value * second_value) / 16.,
        (3. * same_character + 6. * different_characters - 9. * both_sites) / 16.,
    )


def decompose(model):
    """Return sampled leaf pairs, mean, and the two unscaled covariance matrices."""
    pairs = tuple(combinations(range(model.taxa), 2))
    means = np.array([pair_mean(model, pair) for pair in pairs])
    coal = np.zeros((len(pairs), len(pairs)))
    sub = np.zeros_like(coal)
    for i, first in enumerate(pairs):
        for j in range(i + 1):
            c, s = covariance_entry(model, first, pairs[j])
            coal[i, j] = coal[j, i] = c
            sub[i, j] = sub[j, i] = s
    return pairs, means, coal, sub


def corrected_delta(means, coal, sub, loci, sites):
    """Population METAL transform and its first-order combined covariance."""
    if loci < 1 or sites < 1:
        raise ValueError("positive locus and site counts are required")
    survival = 1. - 4. * means / 3.
    if np.any(survival <= 0):
        raise ValueError("the population JC inverse must be interior")
    jacobian = 4. / (3. * survival)
    return -np.log1p(-4. * means / 3.), (
        np.outer(jacobian, jacobian) * (coal + sub / sites) / loci
    )
