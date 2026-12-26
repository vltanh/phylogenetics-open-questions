"""Exact posterior evidence and pair distances for a calibrated nearest-tree prior."""

from fractions import Fraction
from math import prod


def topology_count(tips):
    if tips < 4:
        raise ValueError("the nearest-tree construction needs at least four tips")
    return prod(2*k-3 for k in range(3, tips))


def distance(a, b):
    return len(a-b)


def canonical(side, full):
    return full ^ side if side & 1 else side


def split_children(side, orientations):
    subclusters = [part for part in orientations if part != side and part & side == part]
    child = max(subclusters, key=int.bit_count)
    return child, side ^ child


def incident_triads(tree, tips):
    """Generate each one-edge contraction and its three binary refinements.

    Internal splits are integer masks on the side excluding taxon 0.
    """
    full = (1 << tips)-1
    pendant = {1 << i for i in range(tips)}
    orientations = pendant | set(tree)
    orientations |= {full ^ part for part in orientations}
    for split in tree:
        a, b = split_children(split, orientations)
        c, d = split_children(full ^ split, orientations)
        key = tree - {split}
        yield key, (tree, key | {canonical(a | c, full)}, key | {canonical(a | d, full)})


def balanced_pair_bound(genes, clique):
    if genes < 2 or clique < 1:
        raise ValueError("need two loci and a positive clique size")
    small, remainder = divmod(genes, clique)
    equal = (clique-remainder)*small*(small-1) + remainder*(small+1)*small
    return 1-Fraction(equal, genes*(genes-1))


def posterior_pair(loci, tips, near_mass, first, second):
    """Use sparse likelihood maps on valid binary topology split sets.

    Missing entries are exact zeros. `near_mass` is the prior probability that
    distinct loci choose two trees at one NNI move. Returns evidence, then the
    posterior probability of different topologies for the queried pair.
    """
    if not 0 <= first < len(loci) or not 0 <= second < len(loci) or first == second:
        raise ValueError("select two distinct valid loci")
    near_mass = Fraction(near_mass)
    if not 0 <= near_mass <= Fraction(2,3):
        raise ValueError("projectively consistent near mass must be in [0,2/3]")
    total = topology_count(tips)
    mixing = 3*near_mass/2
    constant = (1-mixing)/total
    triangle_weight = mixing/(total*(tips-3)//3)
    relevant = set().union(*(row.keys() for row in loci))
    evidence = Fraction(0)
    near = Fraction(0)
    seen = set()
    for tree in relevant:
        evidence += constant * prod(row.get(tree, 0) for row in loci)
        if not triangle_weight:
            continue
        for key, refinements in incident_triads(tree, tips):
            if key in seen:
                continue
            seen.add(key)
            sums = [sum(row.get(t, 0) for t in refinements) for row in loci]
            contribution = triangle_weight * prod(sums) / 3**len(loci)
            evidence += contribution
            if contribution:
                same = sum(loci[first].get(t, 0)*loci[second].get(t, 0) for t in refinements)
                near += contribution * (1 - Fraction(same, sums[first]*sums[second]))
    if evidence <= 0:
        raise ValueError("data must have positive evidence under the chosen distance law")
    return evidence, near/evidence
