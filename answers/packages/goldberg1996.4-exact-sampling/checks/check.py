#!/usr/bin/env python3
"""Exact constrained counts and draws for finite labelled trees."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod
from random import Random


def add(p, q, sign=1):
    result = Counter(p)
    for exponent, coefficient in q.items():
        result[exponent] += sign * coefficient
    return {exponent: coefficient for exponent, coefficient in result.items() if coefficient}


def multiply(p, q, caps):
    terms = Counter()
    for x, a in p.items():
        for y, b in q.items():
            exponent = tuple(i + j for i, j in zip(x, y))
            if all(i <= bound for i, bound in zip(exponent, caps)):
                terms[exponent] += a * b
    return {exponent: coefficient for exponent, coefficient in terms.items() if coefficient}


def dot(left, right, caps):
    total = {}
    for a, b in zip(left, right):
        total = add(total, multiply(a, b, caps))
    return total


def characteristic(matrix, caps):
    """Berkowitz's division-free recursion, coefficients in decreasing degree."""
    one = {(0,) * len(caps): 1}
    n = len(matrix)
    if not n:
        return [one]
    minor = [row[1:] for row in matrix[1:]]
    row = matrix[0][1:]
    col = [entries[0] for entries in matrix[1:]]
    coefficients = [one, add({}, matrix[0][0], -1)]
    for j in range(n - 1):
        coefficients.append(add({}, dot(row, col, caps), -1))
        if j + 1 < n - 1:
            col = [dot(r, col, caps) for r in minor]
    tail = characteristic(minor, caps)
    result = []
    for i in range(n + 1):
        total = {}
        for j in range(min(i + 1, n)):
            total = add(total, multiply(coefficients[i - j], tail[j], caps))
        result.append(total)
    return result


def coordinates(profiles, targets):
    observed = {(j, state) for profile in profiles for j, state in enumerate(profile)}
    return sorted(observed | targets.keys())


def rooted_histogram(profiles, allowed, targets):
    """Count component vectors in sorted character-state order, including cap keys."""
    if not profiles or len(allowed) != len(profiles):
        raise ValueError("supply at least one profile and a parent domain per vertex")
    if any(len(profile) != len(profiles[0]) for profile in profiles):
        raise ValueError("vertex profiles must use the same characters")
    keys = coordinates(profiles, targets)
    if any(not 0 <= j < len(profiles[0]) for j, _ in keys):
        raise ValueError("component caps must refer to existing characters")
    root_counts = tuple(int(profiles[0][j] == state) for j, state in keys)
    caps = tuple(targets.get(key, len(profiles)) - offset for key, offset in zip(keys, root_counts))
    if any(c < 0 for c in caps):
        return {}
    n = len(profiles)
    matrix = [[{} for _ in range(n - 1)] for _ in range(n - 1)]
    for child in range(1, n):
        for parent in dict.fromkeys(allowed[child]):
            if not 0 <= parent < n:
                raise ValueError("parent indices must be vertices")
            if child == parent:
                continue
            add_degree = tuple(int(profiles[child][j] == s != profiles[parent][j]) for j, s in keys)
            if not all(x <= b for x, b in zip(add_degree, caps)):
                continue
            term = {add_degree: 1}
            matrix[child - 1][child - 1] = add(matrix[child - 1][child - 1], term)
            if parent:
                matrix[parent - 1][child - 1] = add(matrix[parent - 1][child - 1], term, -1)
    raw = characteristic(matrix, caps)[-1]
    return {tuple(x + b for x, b in zip(m, root_counts)): (-1)**(n - 1) * c
            for m, c in raw.items()}


def valid_parent_map(parents):
    for node in range(1, len(parents)):
        for _ in parents:
            node = parents[node]
        if node:
            return False
    return True


def brute_counts(profiles, allowed, targets):
    keys = coordinates(profiles, targets)
    histogram = Counter()
    for choices in product(*(dict.fromkeys(parents) for parents in allowed[1:])):
        parents = (0,) + choices
        if not valid_parent_map(parents):
            continue
        observed = []
        for j, s in keys:
            count = sum(profile[j] == s for profile in profiles)
            internal = sum(profiles[x][j] == profiles[parents[x]][j] == s
                           for x in range(1, len(parents)))
            observed.append(count - internal)
        if all(count <= targets.get(key, len(profiles)) for count, key in zip(observed, keys)):
            histogram[tuple(observed)] += 1
    return dict(histogram)


def matching_count(histogram, exact, max_components):
    return sum(
        count for vector, count in histogram.items()
        if all(vector[i] == value for i, value in exact.items())
        and (max_components is None or max(vector, default=0) == max_components)
    )


def completion_sample(domains, count, rng):
    """Draw an element of a finite constrained product from prefix counts."""
    choices = [tuple(dict.fromkeys(domain)) for domain in domains]
    if not count(choices):
        return None
    for index, domain in enumerate(choices):
        weights = []
        for option in domain:
            choices[index] = (option,)
            weights.append(count(choices))
        draw = rng.randrange(sum(weights))
        for option, weight in zip(domain, weights):
            if draw < weight:
                choices[index] = (option,)
                break
            draw -= weight
    return tuple(domain[0] for domain in choices)


def exact_sample(profiles, allowed, caps, rng, *, exact=None, max_components=None):
    """Uniform rooted labelled tree with caps, exact counts or an exact maximum."""
    if not profiles or len(allowed) != len(profiles):
        raise ValueError("supply at least one profile and a parent domain per vertex")
    caps = dict(caps)
    exact = exact or {}
    for key in exact:
        caps.setdefault(key, len(profiles))
    keys = coordinates(profiles, caps)
    exact_positions = {i: exact[key] for i, key in enumerate(keys) if key in exact}

    def count(parents):
        histogram = rooted_histogram(profiles, parents, caps)
        return matching_count(histogram, exact_positions, max_components)

    return completion_sample(((0,), *allowed[1:]), count, rng)


def root_order(parents):
    """Return child links and a parent-before-child order for a tree rooted at 0."""
    n = len(parents)
    if not n or parents[0] != 0 or any(not 0 <= parent < n for parent in parents):
        raise ValueError("supply a parent map rooted at 0")
    children = [[] for _ in parents]
    for vertex, parent in enumerate(parents[1:], start=1):
        children[parent].append(vertex)
    order = [0]
    for vertex in order:
        order.extend(children[vertex])
    if len(order) != n:
        raise ValueError("every vertex must reach the root")
    return children, order


def assignment_histogram(parents, allowed_states, caps):
    """Count state vectors for one character on the fixed rooted topology."""
    children, order = root_order(parents)
    if len(allowed_states) != len(parents):
        raise ValueError("supply a state domain per vertex")
    size = len(caps)
    domains = [tuple(dict.fromkeys(domain)) for domain in allowed_states]
    if any(not 0 <= state < size for domain in domains for state in domain):
        raise ValueError("each possible state must have a cap")
    if any(cap < 0 for cap in caps):
        return {}
    unit = {(0,) * size: 1}
    memo = {}
    for vertex in reversed(order):
        for state in domains[vertex]:
            poly = unit
            for child in children[vertex]:
                factor = {}
                for other in domains[child]:
                    exponent = tuple(int(i == other and state != other) for i in range(size))
                    incoming = {exponent: 1}
                    factor = add(factor, multiply(incoming, memo[child, other], caps))
                poly = multiply(poly, factor, caps)
            memo[vertex, state] = poly
    total = {}
    for state in domains[0]:
        exponent = tuple(int(i == state) for i in range(size))
        total = add(total, multiply({exponent: 1}, memo[0, state], caps))
    return total


def exact_assignment_sample(parents, allowed_states, caps, rng, *, exact=None, max_components=None):
    """Uniform labelling for one character on a fixed rooted tree."""
    exact = exact or {}
    if any(not 0 <= state < len(caps) for state in exact):
        raise ValueError("each exact state must have a cap")

    def count(domains):
        histogram = assignment_histogram(parents, domains, caps)
        return matching_count(histogram, exact, max_components)

    return completion_sample(allowed_states, count, rng)


def brute_assignments(parents, allowed_states, caps):
    histogram = Counter()
    for states in product(*allowed_states):
        components = tuple(
            int(states[0] == state) + sum(states[v] == state != states[parents[v]]
                                          for v in range(1, len(parents)))
            for state in range(len(caps))
        )
        if all(x <= b for x, b in zip(components, caps)):
            histogram[components] += 1
    return dict(histogram)


class TicketRequired(Exception):
    """A finite test needs to enumerate the next random integer."""


class TicketSource:
    def __init__(self, tickets):
        self.tickets = iter(tickets)

    def randrange(self, bound):
        try:
            return next(self.tickets)
        except StopIteration:
            raise TicketRequired(bound) from None


def exact_draw_law(sampler, tickets=()):
    try:
        sample = sampler(TicketSource(tickets))
        return {sample: Fraction(1)}
    except TicketRequired as required:
        bound, = required.args
    law = Counter()
    for ticket in range(bound):
        for sample, mass in exact_draw_law(sampler, (*tickets, ticket)).items():
            law[sample] += mass / bound
    return dict(law)


def check_constraints():
    profiles = [(0,), (1,), (0,)]
    allowed = [(), (0, 2, 2), (0, 1)]
    caps = {(0, 0): 2, (0, 1): 1, (0, 2): 0}
    assert rooted_histogram(profiles, allowed, caps) == {(1, 1, 0): 2, (2, 1, 0): 1}
    law = exact_draw_law(lambda rng: exact_sample(profiles, allowed, caps, rng,
                                                  exact={(0, 2): 0}))
    assert law == {(0, 0, 0): Fraction(1, 3), (0, 0, 1): Fraction(1, 3),
                   (0, 2, 0): Fraction(1, 3)}
    assert exact_draw_law(lambda rng: exact_sample(profiles, allowed, caps, rng,
                                                   max_components=2)) == {(0, 0, 1): Fraction(1)}
    assert exact_sample(profiles, allowed, caps, Random(0), exact={(0, 2): 1}) is None

    parents = (0, 2, 0)
    allowed_states = [(0, 1), (0,), (0, 1)]
    caps = (2, 2, 0)
    assert assignment_histogram(parents, allowed_states, caps) == brute_assignments(
        parents, allowed_states, caps)
    law = exact_draw_law(lambda rng: exact_assignment_sample(
        parents, allowed_states, caps, rng, exact={2: 0}, max_components=1))
    expected = {(0, 0, 0), (1, 0, 0), (1, 0, 1)}
    assert law == {assignment: Fraction(1, 3) for assignment in expected}
    assert exact_assignment_sample(parents, allowed_states, caps, Random(0),
                                   exact={2: 1}) is None


def check_three_colors():
    colors = (0, 0, 1, 1, 2)
    n = len(colors)
    counts = Counter()
    for word in product(range(n), repeat=n - 2):
        remaining = set(range(n))
        multiplicity = Counter(word)
        components = Counter(colors)
        for neighbor in word:
            leaf = min(v for v in remaining if not multiplicity[v])
            remaining.remove(leaf)
            multiplicity[neighbor] -= 1
            if colors[leaf] == colors[neighbor]:
                components[colors[leaf]] -= 1
        a, b = remaining
        if colors[a] == colors[b]:
            components[colors[a]] -= 1
        counts[tuple(components[s] for s in range(3))] += 1
    sizes = tuple(colors.count(s) for s in range(3))
    expected = {vector: n * prod(
        comb(size - 1, components - 1) * (n - size)**(components - 1) * size**(size - components)
        for size, components in zip(sizes, vector)
    ) for vector in product(*(range(1, size + 1) for size in sizes))}
    allowed = [tuple(v for v in range(n) if v != child) for child in range(n)]
    targets = {(0, state): size for state, size in enumerate(sizes)}
    assert counts == expected == rooted_histogram([(c,) for c in colors], allowed, targets)


def check():
    rng = Random(1996)
    for _ in range(72):
        n = rng.randrange(2, 6)
        profiles = [tuple(rng.randrange(2) for _ in range(2)) for _ in range(n)]
        caps = {(j, s): rng.randrange(1, n + 1) for j, s in
                {(j, s) for profile in profiles for j, s in enumerate(profile)}}
        allowed = [()] + [tuple(v for v in range(n) if v != u and rng.randrange(4))
                          for u in range(1, n)]
        expected = brute_counts(profiles, allowed, caps)
        assert rooted_histogram(profiles, allowed, caps) == expected
        sample = exact_sample(profiles, allowed, caps, rng)
        if sample:
            assert valid_parent_map(sample)
            assert len(brute_counts(profiles, [(p,) for p in sample], caps)) == 1
        else:
            assert not expected

    for n in range(2, 7):
        for red_count in range(1, n):
            blue_count = n - red_count
            profiles = [(0,)] * red_count + [(1,)] * blue_count
            allowed = [()] + [tuple(v for v in range(n) if v != u) for u in range(1, n)]
            caps = {(0, 0): red_count, (0, 1): blue_count}
            actual = rooted_histogram(profiles, allowed, caps)
            expected = {(a, b): prod(comb(size - 1, c - 1) * (n - size)**(c - 1) * size**(size - c)
                                     for size, c in ((red_count, a), (blue_count, b)))
                        for a in range(1, red_count + 1) for b in range(1, blue_count + 1)}
            assert actual == expected
            assert sum(actual.values()) == n**(n - 2)
    for _ in range(48):
        n = rng.randrange(2, 8)
        parents = (0,) + tuple(rng.randrange(v) for v in range(1, n))
        domains = [tuple(s for s in range(3) if rng.randrange(3))
                   or (rng.randrange(3),) for _ in parents]
        caps = tuple(rng.randrange(n) for _ in range(3))
        assert assignment_histogram(parents, domains, caps) == brute_assignments(parents, domains, caps)
    check_constraints()
    check_three_colors()
    print("Verified 72 directed counts and draws, 48 assignment counts, and 15 single-character histograms.")
    print("Exact ticket laws, absent states and arbitrary vertex order passed.")


if __name__ == "__main__":
    check()
