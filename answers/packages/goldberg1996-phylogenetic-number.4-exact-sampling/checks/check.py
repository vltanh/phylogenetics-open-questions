#!/usr/bin/env python3
"""Count and sample small instances by an exact truncated determinant."""

from collections import Counter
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


def rooted_histogram(profiles, allowed, targets):
    keys = sorted({(j, state) for g in profiles for j, state in enumerate(g)})
    root_counts = tuple(int(profiles[0][j] == s) for j, s in keys)
    caps = tuple(targets[k] - c for k, c in zip(keys, root_counts))
    if any(c < 0 for c in caps):
        return {}
    n = len(profiles)
    matrix = [[{} for _ in range(n - 1)] for _ in range(n - 1)]
    for child in range(1, n):
        for parent in allowed[child]:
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
    keys = sorted(targets)
    histogram = Counter()
    for choices in product(*allowed[1:]):
        parents = (0,) + choices
        if not valid_parent_map(parents):
            continue
        observed = []
        for j, s in keys:
            count = sum(profile[j] == s for profile in profiles)
            internal = sum(profiles[x][j] == profiles[parents[x]][j] == s
                           for x in range(1, len(parents)))
            observed.append(count - internal)
        if all(n <= targets[k] for n, k in zip(observed, keys)):
            histogram[tuple(observed)] += 1
    return dict(histogram)


def exact_sample(profiles, allowed, caps, rng):
    allowed = list(allowed)
    if not rooted_histogram(profiles, allowed, caps):
        return None
    for child in range(1, len(allowed)):
        weights = []
        for parent in allowed[child]:
            narrowed = list(allowed)
            narrowed[child] = (parent,)
            weights.append(sum(rooted_histogram(profiles, narrowed, caps).values()))
        draw = rng.randrange(sum(weights))
        for parent, weight in zip(allowed[child], weights):
            if draw < weight:
                allowed[child] = (parent,)
                break
            draw -= weight
    return (0,) + tuple(row[0] for row in allowed[1:])


def assignment_histogram(parents, allowed_states, caps):
    size = len(caps)
    unit = {(0,) * size: 1}
    memo = {}
    for vertex in reversed(range(len(parents))):
        children = [i for i, p in enumerate(parents) if i != p and p == vertex]
        for state in allowed_states[vertex]:
            poly = unit
            for child in children:
                factor = {}
                for other in allowed_states[child]:
                    exponent = tuple(int(i == other and state != other) for i in range(size))
                    incoming = {exponent: 1}
                    factor = add(factor, multiply(incoming, memo[child, other], caps))
                poly = multiply(poly, factor, caps)
            memo[vertex, state] = poly
    total = {}
    for state in allowed_states[0]:
        exponent = tuple(int(i == state) for i in range(size))
        total = add(total, multiply({exponent: 1}, memo[0, state], caps))
    return total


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
    print("Verified 72 directed counts and draws, 48 assignment counts, and 15 single-character histograms.")


if __name__ == "__main__":
    check()
