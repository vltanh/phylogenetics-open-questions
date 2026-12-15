#!/usr/bin/env python3
"""Check the diameter geometry and independent-edge sign calculations."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, exp, log
from random import Random


def random_tree(leaves, maximum, rng, uniform):
    graph = {0: {}, 1: {}, 2: {}, 3: {}}
    tips = {1, 2, 3}

    def connect(u, v):
        graph[u][v] = graph[v][u] = rng.randint(1, maximum)

    for i in tips:
        connect(0, i)
    for _ in range(leaves - 3):
        if uniform:
            choices = [(i, j) for i in graph for j in graph[i] if i < j]
            i, j = rng.choice(choices)
        else:
            i = rng.choice(sorted(tips))
            j = next(iter(graph[i]))
        branch, leaf = len(graph), len(graph) + 1
        graph[branch], graph[leaf] = {}, {}
        del graph[i][j]
        del graph[j][i]
        for endpoint in (i, j, leaf):
            connect(branch, endpoint)
        tips.add(leaf)
    return graph, tips


def explore(graph, start):
    parent = {start: None}
    distance = {start: 0}
    stack = [start]
    while stack:
        i = stack.pop()
        for j, length in graph[i].items():
            if j != parent[i]:
                parent[j] = i
                distance[j] = distance[i] + length
                stack.append(j)
    return parent, distance


def path_edges(parent, endpoint):
    path = set()
    while parent[endpoint] is not None:
        other = parent[endpoint]
        path.add(frozenset((endpoint, other)))
        endpoint = other
    return path


def verify_geometry(graph, tips, count, maximum):
    all_distances = {i: explore(graph, i)[1] for i in tips}
    a, b = max(combinations(sorted(tips), 2), key=lambda pair: all_distances[pair[0]][pair[1]])
    parent, distances_a = explore(graph, a)
    diameter = distances_a[b]
    slack = Fraction(9, 10) * diameter
    step = slack / (2 * count + 2)
    if step <= maximum:
        return None
    spine = [b]
    while spine[-1] != a:
        spine.append(parent[spine[-1]])
    spine.reverse()
    selected = []
    for rank in range(1, count + 1):
        vertex = next(i for i in spine if distances_a[i] >= rank * step)
        assert vertex not in (a, b)
        assert rank * step <= distances_a[vertex] <= rank * step + maximum
        outside = next(i for i in graph[vertex] if i not in spine)
        previous = vertex
        while outside not in tips:
            previous, outside = outside, next(i for i in graph[outside] if i != previous)
        assert all_distances[outside][b] >= diameter - slack / 2 - maximum
        for other in selected:
            assert all_distances[outside][other] >= step - maximum
        selected.append(outside)
    parents_b, _ = explore(graph, b)
    return [path_edges(parents_b, leaf) for leaf in selected]


def verify_parity(graph, paths):
    rho = Fraction(4, 5)
    count = len(paths)
    moments = [Fraction(1)]
    for subset in range(1, 2**count):
        edges = set()
        for j, path in enumerate(paths):
            if (subset >> j) & 1:
                edges ^= path
        length = sum(graph[i][j] for i, j in map(tuple, edges))
        moments.append(rho**length)
        assert length > 0
    probabilities = {}
    for signs in product((-1, 1), repeat=count):
        total = sum(moment * product_sign(subset, signs) for subset, moment in enumerate(moments))
        probabilities[signs] = total / (2**count)
    assert sum(probabilities.values()) == 1 and min(probabilities.values()) > 0
    for subset, predicted in enumerate(moments):
        actual = sum(prob * product_sign(subset, signs) for signs, prob in probabilities.items())
        assert actual == predicted
    return len(probabilities)


def product_sign(subset, signs):
    sign = 1
    for j, value in enumerate(signs):
        if (subset >> j) & 1:
            sign *= value
    return sign


def verify_speed():
    lower, upper = 2.0, 5.0
    for _ in range(60):
        mid = (lower + upper) / 2
        if mid * log(2 * exp(1) / mid) > 1:
            lower = mid
        else:
            upper = mid
    alpha = (lower + upper) / 2
    theta = log(alpha / 2)
    assert 4.311 < alpha < 4.312
    assert abs((2 * exp(theta) - 1) / theta - alpha) < 1e-12


def verify_tilt():
    """Evaluate dependent pair products and their cross moments exactly."""
    single = list(product((1, -1), repeat=3))
    r = (Fraction(1, 5), Fraction(1, 4), Fraction(1, 3))
    mass = {x: (1+x[0]*r[0])*(1+x[1]*r[1])*(1+x[2]*r[2])/8 for x in single}
    assert sum(mass.values()) == 1
    second = Fraction()
    shift = Fraction()
    cross = Fraction()
    for sample in product(single, repeat=4):
        weight, left, right = 1, 1, 1
        sum_left = sum_right = 0
        for x, y, z in sample:
            weight *= mass[x, y, z]
            left *= 1 - Fraction(x*z, 2)
            right *= 1 - Fraction(y*z, 2)
            sum_left += x*z
            sum_right += y*z
        if min(sum_left, sum_right) > 0:
            assert max(left, right) <= Fraction(8, 9)
        second += weight * (2-left-right)**2
        shift += weight * left
        cross += weight * left * right
    assert shift == (1-r[0]*r[2]/2)**4
    assert cross == (1-(r[0]+r[1])*r[2]/2+r[0]*r[1]/4)**4
    assert second <= 6 * 2


def verify_finite_majority():
    checked = 0
    for sites in range(1, 31):
        for numerator in range(42):
            r = Fraction(numerator, 41)
            p = (1 + r) / 2
            majority = sum(Fraction(comb(sites, i)) * p**i * (1-p)**(sites-i)
                           for i in range(sites // 2 + 1, sites + 1))
            # Squaring after subtracting 1/2 avoids floating-point square roots.
            assert max(Fraction(), 2*majority-1)**2 <= (1 + r**2)**sites - 1
            bad = 1 - majority
            assert bad >= (1 - r**2)**sites / 4
            if numerator in (0, 1, 11, 24, 41):
                weights = [Fraction(comb(sites, i)) * p**i * (1-p)**(sites-i)
                           for i in range(sites + 1)]
                tilt = [(1-r)**i * (1+r)**(sites-i) for i in range(sites+1)]
                reverse = [u*w for u, w in zip(weights, tilt)]
                assert reverse == list(reversed(reverse))
                assert sum(reverse) == sum(w*u for w, u in zip(tilt, reverse))
                assert sum(reverse) == (1 - r**2)**sites
            checked += 1
    return checked


if __name__ == "__main__":
    rng = Random(963)
    geometry_checks = 0
    pattern_checks = 0
    for uniform, leaves in ((True, 120), (False, 180)):
        for maximum in (1, 3):
            for _ in range(10):
                graph, tips = random_tree(leaves, maximum, rng, uniform)
                paths = verify_geometry(graph, tips, count=3, maximum=maximum)
                if paths:
                    geometry_checks += 1
                    pattern_checks += verify_parity(graph, paths)
    assert geometry_checks >= 20
    verify_speed()
    verify_tilt()
    majority_checks = verify_finite_majority()
    print("Geometry, sign laws, tilt moments, majority bounds and numerical speed check passed.")
