"""Exact reference scorer for calibrated weighted induced length.

A full candidate is a finite undirected tree supplied as adjacency lists,
with taxon labels on its leaves. A locus gives the observed taxon set,
the two coverage factors, and one observed side and pair of support
factors per internal gene edge. The scorer accepts fitted factors from an
external procedure and does not estimate them.
"""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction as Q


@dataclass(frozen=True)
class MarkedSplit:
    side: frozenset
    support: Q
    conditional_mean: Q


@dataclass(frozen=True)
class Locus:
    taxa: frozenset
    reference_mass: Q
    propensity: Q
    splits: tuple[MarkedSplit, ...]


def restrict_tree(tree, taxa):
    adjacency = {v: set(neighbors) for v, neighbors in tree.items()}
    wanted = frozenset(taxa)
    if len(wanted) < 4 or not wanted <= adjacency.keys():
        raise ValueError("Each scored locus must cover at least four known taxa")
    if any(len(adjacency[v]) != 1 for v in wanted):
        raise ValueError("A sampled label must be a leaf of the candidate")
    pending = deque(v for v in adjacency if len(adjacency[v]) <= 1 and v not in wanted)
    while pending:
        v = pending.popleft()
        if v in adjacency and len(adjacency[v]) <= 1:
            for u in adjacency.pop(v):
                adjacency[u].remove(v)
                if u not in wanted and len(adjacency[u]) <= 1:
                    pending.append(u)
    for v in list(adjacency):
        if v not in wanted and len(adjacency[v]) == 2:
            a, b = adjacency.pop(v)
            adjacency[a].remove(v)
            adjacency[b].remove(v)
            adjacency[a].add(b)
            adjacency[b].add(a)
    if any(len(adjacency[v]) != (1 if v in wanted else 3) for v in adjacency):
        raise ValueError("The restricted candidate must be binary")
    return adjacency


def pair_coefficients(tree, taxa):
    induced = restrict_tree(tree, taxa)
    result = {}
    for a in taxa:
        visited = {a}
        pending = deque([(a, 0)])
        while pending:
            node, edges = pending.popleft()
            if node != a and node in taxa:
                result[a, node] = Q(1, 2 ** (edges - 1))
            for neighbor in induced[node] - visited:
                visited.add(neighbor)
                pending.append((neighbor, edges + 1))
    return result


def split_score(coefficients, taxa, side):
    if not side or not side < taxa:
        raise ValueError("A split must have two nonempty sides")
    return sum((coefficients[a, b] for a in side for b in taxa - side), Q(0))


def induced_score(candidate, loci):
    coefficients_by_mask = {}
    score = Q(0)
    for locus in loci:
        if locus.reference_mass == 0:
            continue
        if not (0 < locus.reference_mass <= 1 and 0 < locus.propensity <= 1):
            raise ValueError("Scored coverage factors must lie in (0, 1]")
        if locus.taxa not in coefficients_by_mask:
            coefficients_by_mask[locus.taxa] = pair_coefficients(candidate, locus.taxa)
        coefficients = coefficients_by_mask[locus.taxa]
        for edge in locus.splits:
            if not (0 <= edge.support <= 1 and 0 < edge.conditional_mean <= 1):
                raise ValueError("Invalid branch support or conditional mean")
            mass = split_score(coefficients, locus.taxa, edge.side)
            score += locus.reference_mass * edge.support * mass / (
                locus.propensity * edge.conditional_mean
            )
    return score


def minimize(candidates, loci):
    """Return every minimum-scoring candidate ID and its exact score."""
    locus_records = tuple(loci)
    scores = {label: induced_score(tree, locus_records) for label, tree in candidates.items()}
    best = min(scores.values())
    return {label for label, score in scores.items() if score == best}, best
