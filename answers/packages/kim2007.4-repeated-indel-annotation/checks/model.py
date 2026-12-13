"""Exact rational coefficient recursion for fixed-alignment indel histories."""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import comb


@dataclass(frozen=True)
class Edge:
    parent: int
    child: int
    time: Fraction
    insert: tuple
    delete: tuple

    def physical_exit(self, length):
        inserts = (length + 1) * sum(self.insert)
        deletes = sum((length + 1 - size) * rate
                      for size, rate in enumerate(self.delete, 1) if size <= length)
        return inserts + deletes

    def clock(self, cap):
        return self.physical_exit(cap)


def positive_tags(word):
    return frozenset(tag for tag in word if tag)


def tag_masks(length, available, sorted_tags):
    """All words with distinct allowed positive tags and anonymous zeros."""
    choices = combinations if sorted_tags else permutations
    for amount in range(min(length, len(available)) + 1):
        for chosen in choices(sorted(available), amount):
            for positions in combinations(range(length), amount):
                row = [0] * length
                for at, tag in zip(positions, chosen):
                    row[at] = tag
                yield tuple(row)


def ordered(word):
    tags = tuple(tag for tag in word if tag)
    return tags == tuple(sorted(tags))


def neighbors(word, demand, edge, cap, clock):
    """Uniformization weights with actual exits, independent of tag alternatives."""
    length = len(word)
    if clock == 0:
        return {(word, "V"): Fraction(1)}
    out = defaultdict(Fraction)
    exist = positive_tags(word)
    self_weight = 1 - Fraction(edge.physical_exit(length), clock)
    if self_weight:
        out[word, "V"] = self_weight
    for size, rate in enumerate(edge.insert, 1):
        if not rate or length + size > cap:
            continue
        weight = Fraction(rate, clock)
        variants = tuple(tag_masks(size, demand - exist, sorted_tags=False))
        for at in range(length + 1):
            for inserted in variants:
                after = word[:at] + inserted + word[at:]
                out[after, "I"] += weight
    for size, rate in enumerate(edge.delete, 1):
        if not rate:
            continue
        weight = Fraction(rate, clock)
        for at in range(length + 1 - size):
            lost = word[at:at + size]
            if demand.isdisjoint(lost):
                out[word[:at] + word[at + size:], "D"] += weight
    return out


def prune(edges, observed, root_lengths, cap, clock_weights, *,
          retain_side_tags=False, sorted_tags=False, constraints=None,
          event_weights=None):
    """Return the likelihood after scaling by any common Poisson factor.

    clock_weights[e][j] weights exactly j clock steps on edge e.
    Use t*clock powers divided by factorials for the Poisson series.
    Node occupancy and node-order constraints keep tags in side branches.
    Vertex 0 is the root and observed assigns a row to every leaf.
    """
    constraints = constraints or {}
    event_weights = event_weights or {}
    retain_side_tags = retain_side_tags or sorted_tags or bool(constraints)
    if any(len(set(word)) != len(word) or any(tag <= 0 for tag in word)
           for word in observed.values()):
        raise ValueError("Leaf words must contain distinct positive column tags")
    if sorted_tags and any(not ordered(word) for word in observed.values()):
        raise ValueError("The displayed leaf rows must follow their column order")
    child_edges = defaultdict(list)
    for edge in edges:
        child_edges[edge.parent].append(edge)

    @cache
    def demand_at(node):
        if node in observed:
            return positive_tags(observed[node])
        return frozenset().union(*(demand_at(edge.child) for edge in child_edges[node]))

    @cache
    def shared_at(node):
        seen, shared = set(), set()
        for edge in child_edges[node]:
            child = demand_at(edge.child)
            shared.update(seen & child)
            seen.update(child)
        return frozenset(shared)

    @cache
    def node_weight(node, word):
        here = positive_tags(word)
        if sorted_tags and not ordered(word):
            return Fraction(0)
        if not shared_at(node) <= here:
            return Fraction(0)
        if node in constraints:
            presence, absence = constraints[node]
            if not set(presence) <= here or not here.isdisjoint(absence):
                return Fraction(0)
        if node in observed:
            return Fraction(word == observed[node])
        mass = Fraction(1)
        for edge in child_edges[node]:
            wanted = demand_at(edge.child)
            projected = word if retain_side_tags else tuple(x if x in wanted else 0 for x in word)
            mass *= sum(weight * evolve(edge, projected, ticks)
                        for ticks, weight in enumerate(clock_weights[edge]) if weight)
        return mass

    @cache
    def transitions(edge, word):
        return neighbors(word, demand_at(edge.child), edge, cap, edge.clock(cap))

    @cache
    def evolve(edge, word, ticks):
        if ticks == 0:
            return node_weight(edge.child, word)
        result = Fraction(0)
        weights = event_weights.get(edge, {})
        for (after, kind), value in transitions(edge, word).items():
            result += value * weights.get(kind, 1) * evolve(edge, after, ticks - 1)
        return result

    return sum(probability * sum(node_weight(0, word)
                                 for word in tag_masks(length, demand_at(0), sorted_tags))
               for length, probability in root_lengths.items() if length <= cap)


def poisson_weights(edge, cap, last_tick):
    mean = edge.time * edge.clock(cap)
    total = Fraction(1)
    out = [total]
    for k in range(1, last_tick + 1):
        total *= Fraction(mean, k)
        out.append(total)
    return tuple(out)


def exp_interval(x, terms):
    """Rational lower and upper bounds for exp(x) at x >= 0."""
    x = Fraction(x)
    if x < 0 or terms + 2 <= x:
        raise ValueError("Nonnegative argument and terms + 2 > argument required")
    partial = weight = Fraction(1)
    for k in range(1, terms + 1):
        weight *= x / k
        partial += weight
    first_omitted = weight * x / (terms + 1)
    return partial, partial + first_omitted / (1 - x / (terms + 2))


def clock_tail(edge, cap, last_tick, exp_terms):
    weights = poisson_weights(edge, cap, last_tick)
    lo_exp, hi_exp = exp_interval(edge.time * edge.clock(cap), exp_terms)
    total = sum(weights)
    return max(0, 1 - total / lo_exp), 1 - total / hi_exp


def path_integrals(edges, quantity):
    incoming = {edge.child: edge for edge in edges}

    @cache
    def integral(node):
        if node == 0:
            return Fraction(0)
        edge = incoming[node]
        return integral(edge.parent) + edge.time * quantity(edge)

    return integral


def cap_tail_support(edges, observed, root_lengths, cap, exp_terms):
    """First-moment bound for crossing the cap on any root-to-leaf path."""
    height = path_integrals(edges, lambda edge: sum(
        size * rate for size, rate in enumerate(edge.insert, 1)))
    total = sum(probability for length, probability in root_lengths.items() if length > cap)
    initial_mean = sum((length + 1) * probability for length, probability in root_lengths.items()
                       if length <= cap)
    for leaf in observed:
        _, factor = exp_interval(height(leaf), exp_terms)
        total += initial_mean * factor / (cap + 2)
    return min(1, total)


def yule_tail_bound(length, cap, max_birth, p_lower):
    """Domination by block-size-scaled integer-shape negative-binomial births."""
    if length > cap:
        return Fraction(1)
    shape = (length + max_birth) // max_birth
    limit = (cap - length) // max_birth
    remaining_mass = sum(comb(shape + jumps - 1, jumps) * (1 - p_lower) ** jumps
                         for jumps in range(limit + 1)) * p_lower ** shape
    return 1 - remaining_mass


def cap_tail_bounded(edges, observed, root_lengths, cap, exp_terms):
    """Sharper cap bound when all insertions have a fixed maximum size."""
    max_birth = max((size for edge in edges for size, rate in enumerate(edge.insert, 1)
                    if rate), default=0)
    if not max_birth:
        return sum(probability for length, probability in root_lengths.items() if length > cap)
    intensity = path_integrals(edges, lambda edge: max_birth * sum(edge.insert))
    total = sum(probability for length, probability in root_lengths.items() if length > cap)
    for leaf in observed:
        _, birth_exp = exp_interval(intensity(leaf), exp_terms)
        total += sum(probability * yule_tail_bound(length, cap, max_birth, 1 / birth_exp)
                     for length, probability in root_lengths.items() if length <= cap)
    return min(1, total)


def likelihood_bracket(edges, observed, root_lengths, cap, ticks, exp_terms, **kwargs):
    """Rational bracket, scaled retained mass and total omitted-history bound."""
    if any(not 0 <= weight <= 1 for factors in kwargs.get("event_weights", {}).values()
           for weight in factors.values()):
        raise ValueError("The likelihood bracket requires marking weights in [0, 1]")
    weights = {edge: poisson_weights(edge, cap, ticks[edge]) for edge in edges}
    polynomial = prune(edges, observed, root_lengths, cap, weights, **kwargs)
    mean_total = sum(edge.time * edge.clock(cap) for edge in edges)
    exp_low, exp_high = exp_interval(mean_total, exp_terms)
    retained_low, retained_high = polynomial / exp_high, polynomial / exp_low
    missing = min(
        cap_tail_support(edges, observed, root_lengths, cap, exp_terms),
        cap_tail_bounded(edges, observed, root_lengths, cap, exp_terms),
    )
    missing += sum(clock_tail(edge, cap, ticks[edge], exp_terms)[1] for edge in edges)
    return retained_low, min(1, retained_high + missing), min(1, missing)
