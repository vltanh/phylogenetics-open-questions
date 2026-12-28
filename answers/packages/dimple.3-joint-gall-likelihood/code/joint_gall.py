"""Exact saturated triplet pseudolikelihood over every rooted gall resolution."""

from fractions import Fraction
from itertools import combinations
from math import prod


def triples_with_counts(labels, counts):
    """Validate supported triplet count entries and return a normalized table."""
    valid = set(combinations(labels, 3))
    for subset, row in counts.items():
        if subset not in valid or not set(row) <= set(subset):
            raise ValueError("triplet keys must follow the supplied taxon order")
        if any(not isinstance(c, int) or c < 0 for c in row.values()):
            raise ValueError("counts must be nonnegative integers")
    return counts


def trinet_gall(h, left, right):
    return ("gall", h, frozenset((tuple(left), tuple(right))))


def weighted_triplet(triple, left_outgroup, right_outgroup, gamma, eps, counts, tail):
    """Saturation, or a one-sided finite-length bound, for a triplet."""
    def probability(x):
        mass = gamma * (x == left_outgroup) + (1 - gamma) * (x == right_outgroup)
        return eps / 3 + (1 - eps) * (mass + tail * (1 - mass) / 3)
    return prod((probability(x)**count for x, count in counts.get(triple, {}).items()), start=Fraction(1))


def candidate_solver(taxa, counts, smoothing, grid, constraints=None, hybrids=None, upper_tail=0):
    """Return (score, hybrid, left, right, gamma) or None if infeasible.

    Triplet and constraint keys use the order of taxa. Each count row maps
    surviving outgroup labels to integer counts. Constraints have the form
    ('tree', outgroup) or ('gall', hybrid, frozenset(two arm tuples)).
    A positive upper_tail scores the finite-length upper envelope. When
    it bounds exp(-L), the returned maximum bounds the true objective.
    """
    taxa = tuple(taxa)
    n = len(taxa)
    if n < 3 or len(set(taxa)) != n:
        raise ValueError("at least three distinct taxa are required")
    eps, tail_bound = Fraction(smoothing), Fraction(upper_tail)
    if not (0 <= eps <= 1 and 0 <= tail_bound <= 1 and (eps or tail_bound)):
        raise ValueError("smoothing and upper tail must lie in [0,1] with at least one positive")
    counts = triples_with_counts(taxa, counts)
    rank = {label: i for i, label in enumerate(taxa)}
    constraints = {} if constraints is None else constraints
    if not set(constraints) <= set(combinations(taxa, 3)):
        raise ValueError("invalid constrained triple")
    candidates = taxa if hybrids is None else tuple(hybrids)
    if not set(candidates) <= set(taxa):
        raise ValueError("candidate hybrids must belong to taxa")
    grid = tuple(map(Fraction, grid))
    if not grid or any(not 0 <= g <= 1 for g in grid):
        raise ValueError("inheritance grid must be nonempty and lie in [0,1]")

    def key(x, y, z):
        return tuple(sorted((x, y, z), key=rank.__getitem__))

    def factor(triple, out_a, out_b, gamma, topology):
        if triple in constraints and constraints[triple] != topology:
            return Fraction(0)
        return weighted_triplet(triple, out_a, out_b, gamma, eps, counts, tail_bound)

    best = None
    for h in candidates:
        ordinary = [x for x in taxa if x != h]
        m = len(ordinary)
        full = (1 << m) - 1
        members = [tuple(i for i in range(m) if mask & (1 << i))
                   for mask in range(full + 1)]
        pure = {}
        for triple_indices in combinations(range(m), 3):
            a, b, c = (ordinary[i] for i in triple_indices)
            triple = key(a, b, c)
            for label, i in zip((a, b, c), triple_indices):
                tail = tuple(j for j in triple_indices if j != i)
                pure[(i,) + tail] = factor(triple, label, label, Fraction(1), ("tree", label))
        for gamma in grid:
            within = {}
            across = {}
            for i, j in combinations(range(m), 2):
                for u, v in ((i, j), (j, i)):
                    a, b = ordinary[u], ordinary[v]
                    triple = key(h, a, b)
                    mono = trinet_gall(h, (a, b), ())
                    within[0, u, v] = factor(triple, a, h, gamma, mono)
                    within[1, u, v] = factor(triple, h, a, gamma, mono)
                    across[u, v] = factor(triple, b, a, gamma, trinet_gall(h, (a,), (b,)))

            values = []
            choices = []
            for side in range(2):
                value = [Fraction(1)] + [Fraction(0)] * full
                first = [None] * (full + 1)
                for mask in range(1, full + 1):
                    for i in members[mask]:
                        tail = mask ^ (1 << i)
                        candidate = value[tail]
                        for j, k in combinations(members[tail], 2):
                            candidate *= pure[i, j, k]
                        for j in members[tail]:
                            candidate *= within[side, i, j]
                        if first[mask] is None or candidate > value[mask]:
                            value[mask], first[mask] = candidate, i
                values.append(value)
                choices.append(first)

            for left in range(full + 1):
                right = full ^ left
                value = values[0][left] * values[1][right]
                for group, other in ((left, right), (right, left)):
                    for j, k in combinations(members[group], 2):
                        for i in members[other]:
                            value *= pure[i, j, k]
                for i in members[left]:
                    for j in members[right]:
                        value *= across[i, j]
                if value == 0 or (best is not None and value <= best[0]):
                    continue
                arms = []
                for side, mask in enumerate((left, right)):
                    order = []
                    while mask:
                        i = choices[side][mask]
                        order.append(ordinary[i])
                        mask ^= 1 << i
                    arms.append(tuple(order))
                best = (value, h, *arms, gamma)
    return best


def critical_grid(taxa, counts, smoothing):
    """Inheritance values attaining the continuous optimum of the saturated model.

    Each informative observation contributes either the first or the second
    affine probability. Their total exponent cannot exceed the largest number
    of observations through any one taxon.
    """
    taxa = tuple(taxa)
    triples_with_counts(taxa, counts)
    eps = Fraction(smoothing)
    if not 0 < eps <= 1:
        raise ValueError("the saturated score requires positive smoothing at most one")
    if eps == 1:
        return (Fraction(0),)
    limit = max((sum(sum(row.values()) for subset, row in counts.items() if x in subset)
                 for x in taxa), default=0)
    values = {Fraction(0), Fraction(1)}
    low = eps / 3
    for total in range(2, limit + 1):
        for a in range(1, total):
            g = ((1-low) * a / total - low) / (1-eps)
            if 0 < g < 1:
                values.add(g)
    return tuple(sorted(values))


def continuous_solver(taxa, counts, smoothing, constraints=None, hybrids=None):
    """Maximize the smoothed saturated gall likelihood over the closed interval."""
    taxa = tuple(taxa)
    grid = critical_grid(taxa, counts, smoothing)
    return candidate_solver(taxa, counts, smoothing, grid, constraints, hybrids)
