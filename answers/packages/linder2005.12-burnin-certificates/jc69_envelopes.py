"""Exact rational JC69 likelihood enclosures on a rooted tree.

The tree is a nested tuple with labels at leaves. Each edge is addressed
by its sequence of child positions from the root, e.g. (1, 0).
Patterns map each observed leaf label to an integer from 0 to 3.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import prod


def transition(z, a, b):
    return (1 + (3 if a == b else -1) * z) / 4


def leaf_paths(tree, prefix=()):
    if not isinstance(tree, tuple):
        return {tree: prefix}
    return {
        leaf: path
        for i, child in enumerate(tree)
        for leaf, path in leaf_paths(child, (*prefix, i)).items()
    }


def site_bounds(tree, box, observations, prefix=()):
    if not isinstance(tree, tuple):
        allowed = tuple(Q(tree not in observations or observations[tree] == a) for a in range(4))
        return allowed, allowed

    children = []
    for i, child in enumerate(tree):
        edge = (*prefix, i)
        lo, hi = box[edge]
        lower, upper = site_bounds(child, box, observations, edge)
        enter_low = [
            sum(min(transition(lo, a, b), transition(hi, a, b)) * lower[b]
                for b in range(4))
            for a in range(4)
        ]
        enter_high = [
            sum(max(transition(lo, a, b), transition(hi, a, b)) * upper[b]
                for b in range(4))
            for a in range(4)
        ]
        children.append((enter_low, enter_high))
    return tuple(
        tuple(prod(v[index][a] for v in children) for a in range(4))
        for index in range(2)
    )


def pair_upper(paths, box, site):
    if not site:
        return Q(1)
    if len(site) == 1:
        return Q(1, 4)
    bounds = []
    for a, b in combinations(site, 2):
        edges_a = {paths[a][:j] for j in range(1, len(paths[a])+1)}
        edges_b = {paths[b][:j] for j in range(1, len(paths[b])+1)}
        path_edges = edges_a ^ edges_b
        if site[a] == site[b]:
            bounds.append((1 + 3*prod(box[e][1] for e in path_edges))/16)
        else:
            bounds.append((1 - prod(box[e][0] for e in path_edges))/16)
    return min(bounds)


def likelihood_bounds(tree, box, sites):
    """Return inclusive likelihood bounds for rational fidelity endpoints."""
    paths = leaf_paths(tree)
    if any(not 0 <= low <= high <= 1 for low, high in box.values()):
        raise ValueError("Fidelity endpoints must lie in [0, 1]")
    lower, upper = Q(1), Q(1)
    for site in sites:
        if not set(site) <= paths.keys() or any(a not in range(4) for a in site.values()):
            raise ValueError("A site must specify valid nucleotides on known leaf labels")
        lvec, uvec = site_bounds(tree, box, site)
        lower *= sum(lvec)/4
        upper *= min(Q(1), sum(uvec)/4, pair_upper(paths, box, site))
    return lower, upper


def evidence_bounds(cells):
    """Combine triples (prior mass, likelihood lower, likelihood upper)."""
    return (
        sum(mass*lo for mass, lo, _ in cells),
        sum(mass*hi for mass, _, hi in cells),
    )
