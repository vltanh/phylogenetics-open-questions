"""Finite-action calculations for branch-length priors; uses no third-party packages."""
from fractions import Fraction
from math import prod


def cycles(permutation):
    """Disjoint cycles (including fixed points) of a permutation of range(m)."""
    if sorted(permutation) != list(range(len(permutation))):
        raise ValueError("arc indices must form a permutation")
    result = []
    seen = set()
    for start in range(len(permutation)):
        if start in seen:
            continue
        cycle = []
        v = start
        while v not in seen:
            cycle.append(v)
            seen.add(v)
            v = permutation[v]
        result.append(cycle)
    return result


def fixed_mass(permutation, atoms):
    """Iid coordinates with the listed atom masses and an atomless remainder."""
    atoms = tuple(Fraction(p) for p in atoms)
    if any(p < 0 for p in atoms) or sum(atoms) > 1:
        raise ValueError("atom probabilities must be nonnegative and sum to at most one")
    return prod((sum(p ** len(c) for p in atoms) for c in cycles(permutation) if len(c) > 1),
                start=Fraction(1))


def quotient_volume(group, atoms=()):
    """Mass of one orbit representative relative to the unit-mass labelled chart.

    group lists every automorphism exactly once, by its action on matching arc indices.
    """
    if not group:
        raise ValueError("the group must include its identity")
    return sum(fixed_mass(p, atoms) for p in group) / len(group)


def stabilizer_size(group, lengths):
    """Each permutation acts on the same named arc coordinates."""
    return sum(all(lengths[i] == lengths[j] for i, j in enumerate(p)) for p in group)


def distinct_draw(propose, rng):
    """Draw from the one-representative measure by a fixed-point rejection trial.

    propose() draws a topology with probability proportional to its chart mass,
    then its parameters from the normalized invariant chart law. It returns
    (topology, lengths, group); all proposed group lists must be nonempty.
    The returned labelled vector represents the sampled orbit.
    """
    while True:
        topology, lengths, group = propose()
        p = rng.choice(group)
        if all(lengths[i] == lengths[j] for i, j in enumerate(p)):
            return topology, lengths
