"""Concordance probabilities for a finite, piecewise-constant structured coalescent."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations
import math

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import expm_multiply, spsolve


@dataclass(frozen=True)
class Rates:
    migration: tuple
    coalescence: tuple

    def __post_init__(self):
        n = len(self.coalescence)
        matrix = np.asarray(self.migration, dtype=float)
        diagonal = np.asarray(self.coalescence, dtype=float)
        if n == 0 or matrix.shape != (n, n) or diagonal.shape != (n,):
            raise ValueError("supply one square migration matrix and one rate per deme")
        if (not np.isfinite(matrix).all() or not np.isfinite(diagonal).all()
                or np.any(matrix < 0) or np.any(diagonal < 0)
                or np.any(np.diag(matrix) != 0)):
            raise ValueError("rates must be finite nonnegative with zero migration diagonal")
        object.__setattr__(self, "migration", tuple(tuple(map(float, row)) for row in matrix))
        object.__setattr__(self, "coalescence", tuple(map(float, diagonal)))


@dataclass(frozen=True)
class Rule:
    num_types: int
    root: int | None
    parents: dict
    outcomes: tuple


def first_inter_species_rule():
    pairs = tuple(combinations(range(3), 2))
    return Rule(3, None, {}, pairs)


def monophyletic_rule(topology, species_count):
    """Use indices 0 through species_count - 1 as species labels."""
    parents = {}
    seen = set()

    def visit(node):
        if isinstance(node, int):
            if node < 0 or node >= species_count or node in seen:
                raise ValueError("leaves must be exactly the species indices")
            seen.add(node)
            return node
        a, b = map(visit, node)
        parent = species_count + len(parents)
        parents[tuple(sorted((a, b)))] = parent
        return parent

    root = visit(topology)
    if species_count < 2 or len(seen) != species_count:
        raise ValueError("supply all species in a rooted binary topology")
    return Rule(species_count + len(parents), root, parents, ("success", "failure"))


def events(state, rule, rates):
    """One representative transition at total rate for each move type."""
    k = rule.num_types
    totals = tuple(sum(state[i::k]) for i in range(k))

    def change(*deltas):
        updated = list(state)
        for index, delta in deltas:
            updated[index] += delta
        return tuple(updated)

    def coalesce_distinct(d, c, f):
        pair = (c, f)
        if rule.root is None:
            return pair
        parent = rule.parents.get(pair)
        if totals[c] != 1 or totals[f] != 1 or parent is None:
            return "failure"
        if parent == rule.root:
            return "success"
        return change((d * k + c, -1), (d * k + f, -1), (d * k + parent, 1))

    for d, coalescence in enumerate(rates.coalescence):
        row = state[d * k:(d + 1) * k]
        for c, n in enumerate(row):
            if not n:
                continue
            index = d * k + c
            for target, migration in enumerate(rates.migration[d]):
                if migration:
                    yield change((index, -1), (target * k + c, 1)), n * migration
            if coalescence and n >= 2:
                yield change((index, -1)), math.comb(n, 2) * coalescence
            for f in range(c + 1, k):
                if coalescence and row[f]:
                    yield coalesce_distinct(d, c, f), n * row[f] * coalescence


def generator(distribution, rule, rates):
    """Enumerate reachable states and build a sparse row generator."""
    states = list(dict.fromkeys((*rule.outcomes, *distribution)))
    locations = {state: i for i, state in enumerate(states)}
    src, dst, values = [], [], []
    for i, state in enumerate(states):
        if state in rule.outcomes:
            continue
        exit_rate = 0.
        for target, rate in events(state, rule, rates):
            if target not in locations:
                locations[target] = len(states)
                states.append(target)
            src.append(i)
            dst.append(locations[target])
            values.append(rate)
            exit_rate += rate
        src.append(i)
        dst.append(i)
        values.append(-exit_rate)
    q = coo_matrix((values, (src, dst)), shape=(len(states), len(states))).tocsr()
    return states, q


def finite_epoch(distribution, rule, rates, time):
    if not math.isfinite(time) or time < 0:
        raise ValueError("finite epochs need a nonnegative finite duration")
    if time == 0:
        return distribution
    states, q = generator(distribution, rule, rates)
    initial = np.array([distribution.get(state, 0.) for state in states])
    ending = expm_multiply(q.T * time, initial)
    return {state: float(p) for state, p in zip(states, ending) if p > 0.}


def boundary(distribution, rule, transition):
    """Independently send each lineage through a specified deme assignment matrix."""
    transition = np.asarray(transition, dtype=float)
    if (transition.ndim != 2 or not np.isfinite(transition).all() or np.any(transition < 0)
            or not np.allclose(transition.sum(axis=1), 1., atol=1e-14, rtol=0.)):
        raise ValueError("a boundary matrix must be row stochastic")
    k = rule.num_types
    target_count = transition.shape[1]
    out = defaultdict(float)
    for state, probability in distribution.items():
        if state in rule.outcomes:
            out[state] += probability
            continue
        if transition.shape[0] * k != len(state):
            raise ValueError("boundary input does not match source deme count")
        mapped = {(0,) * (target_count * k): probability}
        for i, multiplicity in enumerate(state):
            c, source = i % k, i // k
            dests = [(d * k + c, p) for d, p in enumerate(transition[source]) if p]
            if len(dests) == 1:
                index, _ = dests[0]
                mapped = {a[:index] + (a[index] + multiplicity,) + a[index + 1:]: p
                          for a, p in mapped.items()}
                continue
            for _ in range(multiplicity):
                updated = defaultdict(float)
                for counts, p in mapped.items():
                    for index, q in dests:
                        key = counts[:index] + (counts[index] + 1,) + counts[index + 1:]
                        updated[key] += p * q
                mapped = updated
        for counts, p in mapped.items():
            out[counts] += p
    return dict(out)


def eventual(distribution, rule, rates):
    """Compute absorption in an eventual coalescing homogeneous common ancestor."""
    states, q = generator(distribution, rule, rates)
    count = len(rule.outcomes)
    out = np.array([distribution.get(x, 0.) for x in rule.outcomes])
    if count == len(states):
        return dict(zip(rule.outcomes, map(float, out)))
    reverse = q.T.tocsr()
    reachable = set(range(count))
    frontier = list(reachable)
    for i in frontier:
        for j in reverse.indices[reverse.indptr[i]:reverse.indptr[i + 1]]:
            if j not in reachable:
                reachable.add(j)
                frontier.append(j)
    if len(reachable) < len(states):
        raise ValueError("the final epoch must allow eventual coalescence from every reachable state")
    rhs = q[count:, :count].toarray()
    absorption = np.column_stack([spsolve(-q[count:, count:], b) for b in rhs.T])
    start = np.array([distribution.get(x, 0.) for x in states[count:]])
    return dict(zip(rule.outcomes, map(float, out + start @ absorption)))


def solve(samples, rule, epochs, final, *, observe_after=None):
    """Return event masses at a boundary and eventual absorption probabilities.

    Sample rows are demes. Epoch triples are (duration, rates, boundary).
    The checkpoint is the number of completed finite epochs and defaults to
    the terminal epoch boundary.
    """
    epochs = tuple(epochs)
    if observe_after is None:
        observe_after = len(epochs)
    if (not isinstance(observe_after, (int, np.integer))
            or not 0 <= observe_after <= len(epochs)):
        raise ValueError("the checkpoint must index a boundary from zero through len(epochs)")

    def event_masses(distribution):
        return {key: distribution.get(key, 0.) for key in rule.outcomes}

    samples = np.asarray(samples)
    species_count = rule.num_types if rule.root is None else (rule.num_types + 1) // 2
    if (samples.ndim != 2 or samples.shape[1] != species_count or
            not np.issubdtype(samples.dtype, np.integer) or np.any(samples < 0)):
        raise ValueError("sample counts must be nonnegative integers, indexed by deme and sample species")
    if np.any(samples.sum(axis=0) == 0):
        raise ValueError("each species must be sampled at least once")
    samples = np.pad(samples, ((0, 0), (0, rule.num_types - species_count)))
    distribution = {tuple(map(int, samples.ravel())): 1.}
    observed = event_masses(distribution)
    for index, (duration, rates, transition) in enumerate(epochs, start=1):
        if any(len(x) != len(rates.coalescence) * rule.num_types
               for x in distribution if x not in rule.outcomes):
            raise ValueError("demography does not match the current deme count")
        distribution = finite_epoch(distribution, rule, rates, duration)
        distribution = boundary(distribution, rule, transition)
        if index == observe_after:
            observed = event_masses(distribution)
    if any(len(x) != len(final.coalescence) * rule.num_types
           for x in distribution if x not in rule.outcomes):
        raise ValueError("final demography does not match the current deme count")
    return observed, eventual(distribution, rule, final)
