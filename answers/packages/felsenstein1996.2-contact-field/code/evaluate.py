"""Evaluate a contact-graph rate model from rational pruning likelihoods."""

import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from math import prod


def min_fill_order(site_count, scopes):
    """Return a deterministic greedy order for the supplied factor scopes."""
    neighbors = {i: set() for i in range(site_count)}
    for scope in scopes:
        for left, right in combinations(scope, 2):
            neighbors[left].add(right)
            neighbors[right].add(left)

    def score(site):
        adjacent = neighbors[site]
        missing = sum(right not in neighbors[left] for left, right in combinations(adjacent, 2))
        return missing, len(adjacent), site

    order = []
    while neighbors:
        site = min(neighbors, key=score)
        adjacent = neighbors.pop(site)
        for other in adjacent:
            neighbors[other].remove(site)
            neighbors[other].update(adjacent - {other})
        order.append(site)
    return order


def partition(states, factors, order):
    """Return the sum of products and largest replacement scope minus one."""
    rank = {site: step for step, site in enumerate(order)}
    buckets = {site: [] for site in order}
    scalars = []

    def schedule(scope, table):
        if scope:
            buckets[min(scope, key=rank.__getitem__)].append((scope, table))
        else:
            scalars.append(table[()])

    for scope, table in factors:
        schedule(scope, table)

    width = 0
    for site in order:
        bucket = buckets.pop(site)
        remaining = sorted({item for scope, _ in bucket for item in scope} - {site})
        width = max(width, len(remaining))
        positions = {item: index for index, item in enumerate((*remaining, site))}
        projections = [(tuple(positions[item] for item in scope), table) for scope, table in bucket]
        replacement = {}
        for assignment in product(states, repeat=len(remaining)):
            total = Fraction(0)
            for state in states:
                full = (*assignment, state)
                total += prod(table[tuple(full[index] for index in view)] for view, table in projections)
            replacement[assignment] = total
        schedule(tuple(remaining), replacement)

    return prod(scalars, start=Fraction(1)), width


def likelihood(initial, transitions, contacts, emissions, order=None):
    """Return (normalized likelihood, data-pass width) from site likelihoods in [0, 1]."""
    site_count = len(emissions)
    state_count = len(initial)
    if site_count == 0 or state_count == 0:
        raise ValueError("Provide at least one site and one state.")
    if len(transitions) != site_count - 1:
        raise ValueError("Provide a transition matrix for every adjacent pair.")
    states = tuple(range(state_count))
    state_pairs = tuple(product(states, repeat=2))

    def vector(values, *, probabilities=False):
        entries = tuple(Fraction(value) for value in values)
        if len(entries) != state_count or any(value < 0 for value in entries):
            raise ValueError("State vectors must be nonnegative with one entry per state.")
        if probabilities and sum(entries) != 1:
            raise ValueError("The initial distribution and transition rows must sum to one.")
        return entries

    def matrix(values, *, probabilities=False):
        rows = tuple(vector(row, probabilities=probabilities) for row in values)
        if len(rows) != state_count:
            raise ValueError("Matrices need one row and one column per state.")
        return {(i, j): rows[i][j] for i, j in state_pairs}

    prior = [((0,), {(i,): value for i, value in enumerate(vector(initial, probabilities=True))})]
    for site, transition in enumerate(transitions):
        prior.append(((site, site + 1), matrix(transition, probabilities=True)))

    seen = set()
    for left, right, values in contacts:
        edge = (left, right)
        if not 0 <= left < right < site_count or edge in seen:
            raise ValueError("Contact endpoints must be ordered, distinct sites with one factor per pair.")
        seen.add(edge)
        table = matrix(values)
        if any(value == 0 for value in table.values()):
            raise ValueError("Every contact entry must be positive.")
        prior.append((edge, table))

    emission_rows = tuple(vector(values) for values in emissions)
    if any(value > 1 for row in emission_rows for value in row):
        raise ValueError("Emission likelihoods must be at most one.")
    data_factors = [
        ((site,), {(i,): value for i, value in enumerate(values)})
        for site, values in enumerate(emission_rows)
    ]
    if order is None:
        order = min_fill_order(site_count, [scope for scope, _ in prior])
    else:
        order = tuple(order)
    if sorted(order) != list(range(site_count)):
        raise ValueError("The elimination order must be a permutation of the sites.")

    normalizer, _ = partition(states, prior, order)
    evidence, width = partition(states, prior + data_factors, order)
    return evidence / normalizer, width


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=argparse.FileType("r"), help="JSON model with rational strings")
    args = parser.parse_args()
    with args.input as source:
        result, width = likelihood(**json.load(source, parse_float=Fraction))
    print(json.dumps({"likelihood": str(result), "width": width}))


if __name__ == "__main__":
    main()
