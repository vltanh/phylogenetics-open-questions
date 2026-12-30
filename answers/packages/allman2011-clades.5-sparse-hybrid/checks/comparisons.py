"""Evaluate greedy witnesses and sample risks with exact rational arithmetic."""

from fractions import Fraction as Q
from itertools import product
from math import prod

from coalescent import clades, marginals, species_distribution
from infer import compatible, cutoff, infer, invariant_range


def greedy(freq, universe, reverse=False):
    """Greedy consensus with a specified tie order, including unobserved candidates."""

    def key(a):
        return (-freq.get(a, Q()), -a if reverse else a)

    result = set()
    for a in sorted(universe, key=key):
        if all(compatible(a, b) for b in result):
            result.add(a)
    for a in set(universe) - result:
        assert any(
            not compatible(a, b) and freq.get(a, 0) <= freq.get(b, 0) for b in result
        )
    return result


def stage(freq, true, radius=Q()):
    """Classify the comparison only when the interval margins suffice."""
    false = set(freq) - true
    if any(
        all(freq[b] + 2 * radius < freq[a] for b in true if not compatible(a, b))
        for a in false
    ):
        return "anomaly"
    if all(
        any(freq[a] + 2 * radius < freq[b] for b in true if not compatible(a, b))
        for a in false
    ):
        return "protected"
    return "boundary"


def sample_moments(law, true, m, tau):
    p = marginals(law)
    errors = dict.fromkeys(p, Q())
    square = Q()
    weight = Q()
    win = loss = eh = eg = Q()
    lookup = {g: clades(g) for g in law}
    estimates = {}
    for profile in product(law, repeat=m):
        w = prod(law[g] for g in profile)
        weight += w
        key = tuple(sorted(map(repr, profile)))
        if key not in estimates:
            q = {a: Q(sum(a in lookup[g] for g in profile), m) for a in p}
            h = set(infer(q, 4, tau)["clades"])
            g = greedy(q, p)
            b = greedy(q, p, True)
            if stage(q, true) == "anomaly":
                assert true not in (g, b)
            if stage(q, true) == "protected":
                assert true == g == b
            estimates[key] = q, h, g
        q, h, g = estimates[key]
        for a in p:
            errors[a] += w * (q[a] - p[a]) ** 2
        square += w * sum(abs(q[a] - p[a]) for a in p) ** 2
        eh += w * (h != true)
        eg += w * (g != true)
        win += w * (h == true != g)
        loss += w * (h != true == g)
    assert weight == 1 and eg - eh == win - loss
    assert all(errors[a] == p[a] * (1 - p[a]) / m for a in p)
    assert square <= len(p) * sum(errors.values()) <= len(p) * sum(p.values()) / m


def check_comparisons():
    assert cutoff(1) == 1 and cutoff(15) == 1
    assert cutoff(16) == Q(1, 2) and cutoff(10**8) == Q(1, 100)
    T = (((0, 1), 2), 3)
    true = clades(T)
    x, y = Q(17, 20), Q(97, 100)
    law = species_distribution(T, {3: x, 7: y})
    p = marginals(law)
    tau = Q(1, 100)
    assert p[3] == Q(62484559, 180000000) > Q(1, 3) + tau
    assert p[7] == Q(24935441, 120000000) > tau
    assert p[12] - p[7] == Q(3819559, 180000000) > 2 * tau
    gaps = {a: invariant_range(p, a)[0] for a in p}
    assert p[5] == p[6] == Q(35484559, 180000000)
    assert p[9] == p[10] == Q(64985441, 360000000)
    assert p[11] == Q(2231, 12000)
    assert p[13] == p[14] == Q(1649, 12000)
    assert gaps[5] == gaps[6] == Q(3, 20)
    assert gaps[9] == gaps[10] == Q(6664853, 40000000)
    assert gaps[11] == Q(77, 2000)
    assert gaps[13] == gaps[14] == Q(237, 1000)
    assert all(not gaps[a] for a in true)
    assert min(gaps[a] for a in set(p) - true) == Q(875147, 40000000) > 2 * tau
    assert all(p[a] <= Q(1, 3) for a in set(p) - true)
    assert set(infer(p, 4, tau)["clades"]) == true
    assert stage(p, true, tau) == "anomaly"
    assert len(p) * sum(p.values()) / (10**6 * tau**2) == Q(1, 5)
    stable = species_distribution(T, {3: Q(1, 2), 7: Q(1, 2)})
    s = marginals(stable)
    assert stage(s, true, tau) == "protected"
    assert all(invariant_range(s, a)[0] > 2 * tau for a in set(s) - true)
    assert min(invariant_range(s, a)[0] for a in set(s) - true) == Q(15, 32)
    assert s[3] == Q(95, 144) and s[7] == Q(19, 32)
    assert greedy(s, s) == true
    assert 2 * Q(1, 5) < Q(1, 2)
    boundary = species_distribution(T, {3: Q(256, 265), 7: Q(15, 16)})
    b = marginals(boundary)
    assert b[12] == b[7] == Q(349, 1696)
    assert stage(b, true) == "boundary"
    assert greedy(b, b) == true and greedy(b, b, True) == {3, 12}
    assert min(invariant_range(b, a)[0] for a in set(b) - true) == Q(9, 265) > 2 * tau
    assert set(infer(b, 4, tau)["clades"]) == true
    sample_moments(boundary, true, 2, tau)
    sample_moments(law, true, 3, tau)
    sample_moments(stable, true, 2, tau)
    for x, y in product((Q(1, 2), Q(9, 10)), (Q(49, 50), Q(99, 100))):
        p = marginals(species_distribution(T, {3: x, 7: y}))
        projected = marginals(
            species_distribution((T, 4), {3: x, 7: y, 15: Q(1, 2000)})
        )
        assert p[12] == y / 3 - x * y / 6 + x * y**3 / 18
        assert p[7] == 1 - 2 * y / 3 - x * y / 3 + x * y**3 / 6
        assert p[12] - p[7] >= Q(13, 1800)
        assert max(abs(projected[a] - p[a]) for a in (7, 12)) <= Q(3, 1000)
        assert projected[12] - projected[7] > Q(1, 1000)
        assert stage(projected, clades((T, 4)), Q(1, 2000)) == "anomaly"
    print(
        "PASS exact sample moments, greedy tie orders, finite gains and embedded quartets"
    )
