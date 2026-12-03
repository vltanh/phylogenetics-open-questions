"""Signed one-state whole-fragment likelihood using exact arithmetic."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod


def coefficients(parents, edges):
    """Collect the signed nesting weights by the partition of emitting leaves."""
    leaves = tuple(v for v in range(len(parents)) if v not in parents)
    totals = defaultdict(Q)

    def assign(owners, weight):
        n = len(owners)
        if n == len(parents):
            groups = defaultdict(list)
            for i, tip in enumerate(leaves):
                owner = owners[tip]
                if owner is not None:
                    groups[owner].append(i)
            partition = tuple(sorted(tuple(part) for part in groups.values()))
            totals[partition] += weight
            return

        b, e, h, n0 = edges[n]
        parent = parents[n]
        parent_owner = None if parent is None else owners[parent]
        if parent_owner is None:
            options = ((None, Q(1)), (n, -b))
        else:
            options = ((None, e), (n, -e * b), (parent_owner, h), (n, n0))
        for owner, factor in options:
            if factor:
                assign((*owners, owner), weight * factor)

    assign((), Q(1))
    return prod(1 - e[0] for e in edges), dict(totals)


def emissions(parents, trace, profiles):
    """Prune each class on the full tree, with nonemitting leaves unobserved."""
    nodes = range(len(parents))
    children = tuple(tuple(c for c in nodes if parents[c] == v) for v in nodes)
    leaves = tuple(v for v in nodes if not children[v])

    @lru_cache(maxsize=None)
    def column(rate_class, group, letters):
        _, pi, speed, _ = profiles[rate_class]
        active = {leaves[i]: x for i, x in zip(group, letters)}
        messages = {}
        for n in reversed(nodes):
            p = trace[n] ** speed
            if not children[n]:
                likelihood = tuple(Q(n not in active or active[n] == b) for b in (0, 1))
            else:
                likelihood = tuple(prod(messages[v][b] for v in children[n]) for b in (0, 1))
            marginal = sum(pi[b] * likelihood[b] for b in (0, 1))
            if parents[n] is None:
                return marginal
            messages[n] = tuple(p * likelihood[b] + (1 - p) * marginal for b in (0, 1))

    def bind(words):
        @lru_cache(maxsize=None)
        def prefixes(rate_class, group, endpoint):
            if min(endpoint) == 0:
                return 0, Q(1)
            earlier = tuple(x - 1 for x in endpoint)
            zeros, nonzero = prefixes(rate_class, group, earlier)
            letters = tuple(words[i][x] for i, x in zip(group, earlier))
            probability = column(rate_class, group, letters)
            if probability:
                return zeros, nonzero * probability
            return zeros + 1, nonzero

        def fragment(group, endpoint, length):
            last = tuple(endpoint[i] for i in group)
            first = tuple(x - length for x in last)
            total = Q(0)
            for rate_class, (mass, _, _, lengths) in enumerate(profiles):
                draw = mass * lengths(length)
                if not draw:
                    continue
                after_zeros, after_product = prefixes(rate_class, group, last)
                before_zeros, before_product = prefixes(rate_class, group, first)
                if before_zeros == after_zeros:
                    total += draw * after_product / before_product
            return total

        return fragment

    return bind


def likelihood(words, structural, emissions):
    fragment = emissions(words)
    prefactor, coefficients_by_partition = structural
    origin = (0,) * len(words)
    values = {}
    for endpoint in product(*(range(len(word) + 1) for word in words)):
        subtotal = prefactor if endpoint == origin else Q(0)
        for partition, coefficient in coefficients_by_partition.items():
            if not partition or not coefficient:
                continue
            limits = [min(endpoint[i] for i in part) for part in partition]
            for widths in product(*(range(1, bound + 1) for bound in limits)):
                previous = list(endpoint)
                weight = coefficient
                for part, width in zip(partition, widths):
                    for i in part:
                        previous[i] -= width
                    weight *= fragment(part, endpoint, width)
                subtotal -= weight * values[tuple(previous)]
        values[endpoint] = subtotal / coefficients_by_partition[()]
    return values[tuple(map(len, words))]
