"""Rational likelihoods for variable-fragmentation TKF2 histories."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod


def checked_mixture(mixture):
    classes = tuple((Fraction(weight), Fraction(continuation)) for weight, continuation in mixture)
    if any(weight < 0 or not 0 <= continuation < 1 for weight, continuation in classes):
        raise ValueError("Geometric weights must be nonnegative and continuations must lie in [0, 1)")
    if sum(weight for weight, _ in classes) != 1:
        raise ValueError("Geometric weights must sum to one")
    return classes


def mixture_law(classes):
    combined = defaultdict(Fraction)
    for weight, continuation in classes:
        if weight:
            combined[continuation] += weight
    return dict(combined)


def stationary_lengths(r, mixture, cap):
    """Stationary residue-length probabilities from zero through cap."""
    r = Fraction(r)
    if not 0 < r < 1 or type(cap) is not int or cap < 0:
        raise ValueError("Use an insertion-to-deletion ratio in (0, 1) and a nonnegative integer cap")
    mixture = checked_mixture(mixture)
    result = [1 - r]
    tails = [Fraction(0)] * len(mixture)
    for _ in range(cap):
        tails = [w * (1 - rho) * result[-1] + rho * v
                 for (w, rho), v in zip(mixture, tails)]
        result.append(r * sum(tails))
    return result


class Edge:
    """Joint equilibrium pair fragment HMM with emissions M, D and I."""

    def __init__(self, r, mixture, alpha, beta, gamma):
        r, alpha, beta, gamma = map(Fraction, (r, alpha, beta, gamma))
        if not (0 < r < 1 and 0 <= alpha <= 1 and 0 <= beta < 1 and 0 <= gamma <= 1):
            raise ValueError("Use a ratio in (0, 1) and finite branch probabilities in their ranges")
        if (1 - alpha) * (1 - gamma) * r != beta:
            raise ValueError("Branch probabilities must satisfy the stationary TKF fragment relation")
        self.r = r
        self.mixture = checked_mixture(mixture)
        self.zero = (Fraction(0),) * len(self.mixture)
        self.transitions = [
            ((1 - p) * r * alpha, (1 - p) * r * (1 - alpha), p,
             (1 - p) * (1 - r))
            for p in (beta, gamma, beta, beta)
        ]

    def closed_mass(self, previous):
        return [sum((1 - rho) * a for (_, rho), a in zip(self.mixture, row))
                for row in previous[:3]] + [previous[3]]

    def arrive(self, previous, kind):
        closed = self.closed_mass(previous)
        restart = sum(mass * transition[kind]
                      for mass, transition in zip(closed, self.transitions))
        return tuple(rho * old + w * restart
                     for (w, rho), old in zip(self.mixture, previous[kind]))

    def gap(self, start, deleted, inserted):
        """Propagate all D/I interleavings in one match-free rectangle."""
        previous = []
        for p in range(deleted + 1):
            row = []
            for q in range(inserted + 1):
                if p == q == 0:
                    row.append(start)
                    continue
                d = self.arrive(previous[q], 1) if p else self.zero
                i = self.arrive(row[-1], 2) if q else self.zero
                row.append((self.zero, d, i, Fraction(0)))
            previous = row
        return previous[-1]

    def finish(self, previous):
        closed = self.closed_mass(previous)
        return sum(mass * transition[3]
                   for mass, transition in zip(closed, self.transitions))

    def joint(self, n, m, matches):
        """Joint mass of the lengths and exactly these 0-based matched pairs."""
        if type(n) is not int or type(m) is not int or min(n, m) < 0:
            raise ValueError("Sequence lengths must be nonnegative integers")
        previous = (self.zero, self.zero, self.zero, Fraction(1))
        i = j = 0
        for x, y in matches:
            if type(x) is not int or type(y) is not int or not (i <= x < n and j <= y < m):
                raise ValueError("match pairs must be in range and strictly increasing")
            previous = self.gap(previous, x - i, y - j)
            previous = (self.arrive(previous, 0), self.zero, self.zero, Fraction(0))
            i, j = x + 1, y + 1
        return self.finish(self.gap(previous, n - i, m - j))


def matchings(n, m):
    for k in range(min(n, m) + 1):
        for left in combinations(range(n), k):
            for right in combinations(range(m), k):
                yield tuple(zip(left, right))


def history_indels(root, lengths, edges, q):
    """Edges are (parent, child, Edge, ordered match pairs)."""
    return q[lengths[root]] * prod(
        model.joint(lengths[u], lengths[v], matches) / q[lengths[u]]
        for u, v, model, matches in edges
    )


def history_characters(root, lengths, edges, evidence, initial, kernels):
    """Prune site states on every homology component of a rooted history.

    Edges use parent-first order. Evidence maps (vertex, residue index)
    to sets of allowed hidden states. Kernels is a mapping from directed
    edges to square stochastic matrices on those states.
    """
    states = range(len(initial))
    messages = {
        (v, s): tuple(Fraction(i in evidence.get((v, s), states)) for i in states)
        for v, n in lengths.items() for s in range(n)
    }
    nonfounders = set()
    for u, v, _, matches in reversed(tuple(edges)):
        kernel = kernels[u, v]
        for i, j in matches:
            nonfounders.add((v, j))
            left, right = messages[u, i], messages[v, j]
            messages[u, i] = tuple(
                left[a] * sum(kernel[a][b] * right[b] for b in states)
                for a in states
            )
    assert all(v != root for v, _ in nonfounders)
    return prod(sum(probability * entry for probability, entry in zip(initial, message))
                for node, message in messages.items() if node not in nonfounders)


def capped_evidence(root, topology, observed, evidence, initial, kernels, r, mixture, cap):
    """Enumerate an exact small-tree evidence bracket for specified leaf words.

    Topology is a parent-first list of (parent, child, Edge) records.
    Observed gives the residue lengths of observed vertices.
    """
    topology = tuple(topology)
    r = Fraction(r)
    mixture = checked_mixture(mixture)
    law = mixture_law(mixture)
    vertices = {root: None}
    for u, v, model in topology:
        if u not in vertices or v in vertices:
            raise ValueError("Edges must form a rooted tree in parent-first order")
        if model.r != r or mixture_law(model.mixture) != law:
            raise ValueError("All edges must share the stationary length law")
        vertices[v] = None
    if type(cap) is not int or cap < 0 or any(
        v not in vertices or type(n) is not int or n < 0 for v, n in observed.items()
    ):
        raise ValueError("Use nonnegative integer lengths and a nonnegative integer cap")
    initial = tuple(map(Fraction, initial))
    state_count = len(initial)
    if any(p < 0 for p in initial) or sum(initial) != 1:
        raise ValueError("The initial hidden-state probabilities must form a probability vector")
    kernels = {(u, v): tuple(tuple(map(Fraction, row)) for row in kernels[u, v])
               for u, v, _ in topology}
    for kernel in kernels.values():
        if len(kernel) != state_count or any(
            len(row) != state_count or any(p < 0 for p in row) or sum(row) != 1
            for row in kernel
        ):
            raise ValueError("Character kernels must be square and row-stochastic")
    evidence = {key: tuple(allowed) for key, allowed in evidence.items()}
    if any(v not in observed or type(j) is not int or not 0 <= j < observed[v]
           or any(type(state) is not int or not 0 <= state < state_count for state in allowed)
           for (v, j), allowed in evidence.items()):
        raise ValueError("Evidence must refer to observed residues and valid hidden states")
    hidden = tuple(v for v in vertices if v not in observed)
    q = stationary_lengths(r, mixture, max((cap, *observed.values())))
    total = Fraction(0)
    for sizes in product(range(cap + 1), repeat=len(hidden)):
        lengths = dict(observed)
        lengths.update(zip(hidden, sizes))
        choices = [matchings(lengths[u], lengths[v]) for u, v, _ in topology]
        for matches in product(*choices):
            edges = [(u, v, model, pairs)
                     for (u, v, model), pairs in zip(topology, matches)]
            prior = history_indels(root, lengths, edges, q)
            total += prior * history_characters(root, lengths, edges, evidence, initial, kernels)
    omitted = len(hidden) * (1 - sum(q[:cap + 1]))
    return total, min(Fraction(1), total + omitted)
