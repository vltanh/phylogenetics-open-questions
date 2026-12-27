"""Robust trinet decoder and a standalone rooted gall realization."""

from collections import Counter
from fractions import Fraction
from itertools import combinations


class NoMajority(ValueError):
    """A required trinet lacks a strict majority of its available votes."""


def _allowed_hybrids(taxa, hybrid, allowed):
    labels = frozenset(taxa)
    if None in labels:
        raise ValueError("None is reserved for missing values")
    choices = labels if allowed is None else frozenset(allowed)
    if not choices or not choices <= labels:
        raise ValueError("supply a nonempty subset of possible hybrids")
    if hybrid is not None:
        if hybrid not in choices:
            raise ValueError("unknown or excluded hybrid")
        return frozenset({hybrid})
    return choices


def triple_occurrences(taxa, subsets, hybrid=None, allowed=None):
    """Map required triples to the indices of records containing them."""
    taxa = tuple(taxa)
    if len(taxa) < 3 or len(set(taxa)) != len(taxa):
        raise ValueError("at least three distinct taxa are required")
    choices = _allowed_hybrids(taxa, hybrid, allowed)
    labels = set(taxa)
    subsets = tuple(map(frozenset, subsets))
    if any(not s <= labels for s in subsets):
        raise ValueError("subset labels must belong to taxa")
    return {t: tuple(i for i, selected in enumerate(subsets) if set(t) <= selected)
            for t in combinations(taxa, 3) if not choices.isdisjoint(t)}


def weighted_ambiguity(occurrences, weight, erased=()):
    """First indistinguishable integer corruption budget after known erasures."""
    erased = frozenset(erased)
    weight = tuple(weight)
    if any(not isinstance(x, int) or x < 0 for x in weight):
        raise ValueError("integer ambiguity calculation requires nonnegative integer weights")
    bound = None
    witness = None
    for triple, locations in occurrences.items():
        remaining = [weight[i] for i in locations if i not in erased]
        total = sum(remaining)
        reachable = 1
        for value in remaining:
            reachable |= reachable << value
        closest = (reachable & ((1 << (total // 2 + 1)) - 1)).bit_length() - 1
        radius = total - closest
        if bound is None or radius < bound:
            bound, witness = radius, triple
    return bound, witness


def trinet_vote(occurrences, inputs, project, weights=None):
    """Return strict-majority trinet topologies, treating None as an erasure.

    project(input, triple) produces a hashable, canonical rooted trinet.
    A certified decoder can compare the error/erasure budget with the
    weighted ambiguity radius before interpreting the returned topology.
    """
    weights = [1] * len(inputs) if weights is None else list(map(Fraction, weights))
    if len(weights) != len(inputs) or any(w < 0 for w in weights):
        raise ValueError("every potential record needs a nonnegative weight")
    result = {}
    for triple, indices in occurrences.items():
        tally = Counter()
        for i in indices:
            if inputs[i] is not None:
                tally[project(inputs[i], triple)] += weights[i]
        if not tally:
            raise NoMajority(f"no usable records for {triple}")
        winner, weight = tally.most_common(1)[0]
        if 2 * weight <= tally.total():
            raise NoMajority(f"no strict majority on {triple}")
        result[triple] = winner
    return result


def gall_signature(hybrid, left, right, selected):
    """Canonical rooted restriction of a two-arm gall, including trees."""
    selected = frozenset(selected)
    left = tuple(x for x in left if x in selected)
    right = tuple(x for x in right if x in selected)
    if hybrid in selected and (left or right):
        return ("gall", hybrid, frozenset((left, right)))
    clusters = {selected} | {frozenset((x,)) for x in selected}
    for arm in (left, right):
        clusters.update(frozenset(arm[i:]) for i in range(len(arm)))
    return ("tree", frozenset(clusters))


def project_signature(signature, triple):
    """Restrict a rooted gall or tree signature further to a triple."""
    if signature[0] == "gall":
        _, hybrid, arms = signature
        left, right = arms
        return gall_signature(hybrid, left, right, triple)
    if signature[0] != "tree":
        raise ValueError("unknown topology signature")
    selected = frozenset(triple)
    clusters = frozenset(cluster & selected for cluster in signature[1] if cluster & selected)
    return ("tree", clusters)


def decode_gall(taxa, signatures, hybrid=None, allowed=None):
    """Recover a gall from complete voted triples, or its anchored trinet deck."""
    taxa = tuple(taxa)
    choices = _allowed_hybrids(taxa, hybrid, allowed)
    if hybrid is None:
        possible = {topology[1] for topology in signatures.values() if topology[0] == "gall"}
        if len(possible) != 1:
            raise ValueError("the voted signatures do not identify a unique hybrid")
        (hybrid,) = possible
        if hybrid not in choices:
            raise ValueError("the votes identify an excluded hybrid")
    ordinary = tuple(x for x in taxa if x != hybrid)
    order_index = {x: i for i, x in enumerate(taxa)}
    before = Counter()
    relations = {}
    for x, y in combinations(ordinary, 2):
        triple = tuple(sorted((hybrid, x, y), key=order_index.__getitem__))
        topology = signatures.get(triple)
        if not topology or topology[0] != "gall" or topology[1] != hybrid:
            raise ValueError("a required hybrid trinet is missing or incompatible")
        common_arm = next((arm for arm in topology[2] if len(arm) == 2), ())
        relations[frozenset((x, y))] = bool(common_arm)
        if common_arm:
            before[common_arm[1]] += 1
    anchor = ordinary[0]
    first = [anchor, *(x for x in ordinary[1:] if relations[frozenset((anchor, x))])]
    remaining = [x for x in ordinary if x not in first]
    left = tuple(sorted(first, key=before.__getitem__))
    right = tuple(sorted(remaining, key=before.__getitem__))
    if any(gall_signature(hybrid, left, right, t) != observation
           for t, observation in signatures.items()):
        raise ValueError("the voted trinet deck is inconsistent with the gall")
    return hybrid, left, right


def _project_vote(signature, triple):
    """Charge malformed replacements as votes for an invalid topology."""
    try:
        vote = project_signature(signature, triple)
        hash(vote)
        return vote
    except (AttributeError, KeyError, IndexError, TypeError, ValueError):
        return ("invalid",)


def repair_gall(taxa, subsets, observations, weights=None, hybrid=None, allowed=None):
    """Vote, realize the gall, and project the repaired topology to every subset."""
    taxa = tuple(taxa)
    subsets = tuple(map(frozenset, subsets))
    observations = tuple(observations)
    if len(subsets) != len(observations):
        raise ValueError("each subset needs a record or explicit erasure")
    choices = _allowed_hybrids(taxa, hybrid, allowed)
    occurrences = triple_occurrences(taxa, subsets, allowed=choices)
    signatures = trinet_vote(occurrences, observations, _project_vote, weights)
    reduced = decode_gall(taxa, signatures, hybrid, choices)
    return reduced, tuple(gall_signature(*reduced, subset) for subset in subsets)
