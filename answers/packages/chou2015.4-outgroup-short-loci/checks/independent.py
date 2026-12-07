"""Exact checks using internal-state sums and count distributions."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product

from verify import PATTERNS, rooted_site_law, unrooted_site_law


def transition(probability, x, y):
    return probability if x != y else 1 - probability


def independently_rooted_site(edges, pattern):
    a, b, c, d = pattern
    av, bv, cw, dr, vw, wr = edges
    total = F(0)
    for root, w, v in product(range(2), repeat=3):
        total += F(1, 2) * (
            transition(wr, root, w) * transition(vw, w, v)
            * transition(av, v, a) * transition(bv, v, b)
            * transition(cw, w, c) * transition(dr, root, d)
        )
    return total


def two_site_law(edges):
    sites = {pattern: independently_rooted_site(edges, pattern) for pattern in PATTERNS}
    return {(a, b): sites[a] * sites[b] for a, b in product(PATTERNS, repeat=2)}


def counts_error(laws, target):
    counts = {(0, 0, 0): F(1)}
    for law in laws:
        updated = defaultdict(F)
        for pattern, weight in counts.items():
            for observed, probability in enumerate(law):
                successor = tuple(n + (q == observed) for q, n in enumerate(pattern))
                updated[successor] += weight * probability
        counts = updated
    assert sum(counts.values()) == 1
    return sum(
        mass for counts, mass in counts.items()
        if any(q != target and n >= counts[target] for q, n in enumerate(counts))
    )


def check_internal_states():
    cases = [
        (F(0), F(4, 9), F(2, 9), F(1, 2), F(2, 7), F(0)),
        (F(1, 5), F(2, 37), F(1, 5), F(1, 95), F(1, 125), F(7, 111)),
        (F(1, 2), F(1, 2), F(1, 2), F(1, 2), F(0), F(0)),
        (F(0),) * 6,
    ]
    for edges in cases:
        original = rooted_site_law(edges)
        independently = {x: independently_rooted_site(edges, x) for x in PATTERNS}
        assert original == independently
        assert sum(independently.values()) == 1
        d, root = edges[3], edges[5]
        joined_d = d * (1 - root) + (1 - d) * root
        unrooted = unrooted_site_law(0, (*edges[:3], joined_d, edges[4]))
        assert two_site_law(edges) == {
            (x, y): unrooted[x] * unrooted[y] for x, y in product(PATTERNS, repeat=2)
        }


def check_nonidentical_schedules():
    laws = ((F(1, 20), F(9, 10), F(1, 20)), (F(1, 8), F(3, 4), F(1, 8)))
    gap = min(law[1] - max(law[0], law[2]) for law in laws)
    for n in (1, 6, 18, 32, 72):
        for offset in (0, 1):
            schedule = [laws[(offset + j) % 2] for j in range(n)]
            actual = counts_error(schedule, 1)
            power = 128
            # (1-x/power)^power is a rational lower bound for exp(-x).
            lower = 2 * (1 - n * gap**2 / (2 * power))**power
            assert actual <= lower
    assert counts_error([laws[0]] * 4, 1) < counts_error([laws[1]] * 4, 1)


if __name__ == "__main__":
    check_internal_states()
    check_nonidentical_schedules()
    print("Independent internal-state, product-law and nonidentical schedule checks passed.")
