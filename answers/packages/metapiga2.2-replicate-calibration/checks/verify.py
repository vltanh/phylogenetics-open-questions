"""Exact tests for MetaPIGA's published split consensus statistic and run audit."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from calibrate import FIVE_EDGES, FIVE_SPLITS, accepted, five_taxon_law, interval_bracket


def mre(left, right):
    """Mean relative error over the union of observed/displayed splits."""
    keys = set(left) | set(right)
    ratios = []
    for key in keys:
        a, b = left.get(key, Q(0)), right.get(key, Q(0))
        if max(a, b) > 0:
            ratios.append(abs(a - b) / max(a, b))
    return sum(ratios, Q(0)) / len(ratios) if ratios else Q(0)


def prefixes(p, majority=False):
    frequencies = {i: x for i, x in enumerate((p, 1 - p)) if x > 0}
    if majority:
        frequencies = {i: x for i, x in frequencies.items() if x > Q(1, 2)}
    return frequencies


def stopped_quartet(p, majority=False):
    """Enumerate the source-rule comparison with min 2, max 3, streak 1."""
    expected = Q(0)
    for path in product((0, 1), repeat=3):
        mass = prod(p if draw else 1 - p for draw in path)
        previous = prefixes(Q(path[0]), majority)
        updated = prefixes(Q(sum(path[:2]), 2), majority)
        t = 2 if mre(previous, updated) < Q(1, 20) else 3
        expected += mass * Q(sum(path[:t]), t)
    return expected


def check_mre():
    for denominator in range(1, 17):
        for successes in range(denominator + 1):
            p = Q(successes, denominator)
            want = p + p * (1 - p) * (2 * p - 1) / 3
            assert stopped_quartet(p) == want
            assert stopped_quartet(p, majority=True) == want
    n = 43
    common = dict.fromkeys(range(n - 4), Q(1))

    def mixtures(p):
        return common | {n: p, n + 1: 1 - p}

    for a in range(21):
        for b in range(21):
            both = [mixtures(Q(a, 20)), mixtures(Q(b, 20))]
            assert mre(*both) <= Q(2, n - 2) < Q(1, 20)
    assert mre(mixtures(Q(1)), mixtures(Q(0))) == Q(2, n - 2)
    print("152 exact quartet stopping-bias checks per display rule")
    print("441 exact MRE dilution comparisons")


def split_law_check():
    vertices = tuple(combinations(range(1, 6), 2))
    edges = tuple((a, b) for a, b in combinations(vertices, 2) if not set(a) & set(b))
    assert len(vertices) == 10 and len(edges) == 15

    cycle = ((1, 2), (3, 4), (1, 5), (2, 3), (1, 4), (3, 5))
    alternating = [set(), set()]
    for i, left in enumerate(cycle):
        right = cycle[(i + 1) % len(cycle)]
        edge = tuple(sorted((left, right)))
        assert edge in edges
        alternating[i % 2].add(edge)
    assert alternating[0].isdisjoint(alternating[1])

    def marginals(law):
        return tuple(sum(w for edge, w in law.items() if split in edge) for split in vertices)

    laws = [{e: Q(e in support, 3) for e in edges} for support in alternating]
    assert marginals(laws[0]) == marginals(laws[1])
    for eta in (Q(1, 100), Q(1, 10), Q(1, 2)):
        a, b = [{e: (1 - eta) * w + eta / 15 for e, w in law.items()} for law in laws]
        assert all(a[e] > 0 and b[e] > 0 for e in edges)
        assert marginals(a) == marginals(b)
        assert sum(abs(a[e] - b[e]) for e in edges) / 2 == 1 - eta
    print("Exact five-taxon disjoint laws and three full-support mixtures")


def first_crossing(null, actual, alpha, horizon):
    """Exact probability of a mixture-e-value crossing by the stated horizon."""
    live = {0: Q(1)}
    hit = Q(0)
    for n in range(1, horizon + 1):
        next_live = {}
        for successes, mass in live.items():
            for bit, probability in enumerate((1 - actual, actual)):
                k = successes + bit
                next_live[k] = next_live.get(k, Q(0)) + mass * probability
        for k, mass in next_live.items():
            if not accepted(n, k, null, alpha):
                hit += mass
        live = {
            k: mass for k, mass in next_live.items()
            if accepted(n, k, null, alpha)
        }
        assert sum(live.values()) + hit == 1
    return hit


def check_audit():
    null, threshold = Q(31, 53), Q(1, 60)
    control = first_crossing(null, null, threshold, 80)
    assert control <= threshold
    print(f"Crossing probability by 80 at null: {float(control):.8f}")
    for populations in (1, 2, 4, 8):
        actual = 1 - 2 * Q(2, 9) ** populations
        crossing = first_crossing(null, actual, threshold, 80)
        print(f"P={populations}: run probability={float(actual):.8f}, "
              f"crossing probability={float(crossing):.8f}")



def check_flows():
    neighbors = [set() for _ in FIVE_SPLITS]
    for i, j in FIVE_EDGES:
        neighbors[i].add(j)
        neighbors[j].add(i)
    independent = []
    for r in range(1, len(FIVE_SPLITS) + 1):
        for ids in combinations(range(len(FIVE_SPLITS)), r):
            adjacent = set.union(*(neighbors[i] for i in ids))
            if not adjacent.intersection(ids):
                independent.append((ids, adjacent))
    checked = 0
    for denominator in (1, 2):
        for positions in combinations(range(2 * denominator + len(FIVE_SPLITS) - 1),
                                      len(FIVE_SPLITS) - 1):
            cuts = (-1, *positions, 2 * denominator + len(FIVE_SPLITS) - 1)
            weights = [b - a - 1 for a, b in zip(cuts, cuts[1:])]
            expected = all(sum(weights[i] for i in group) <= sum(weights[i] for i in adj)
                           for group, adj in independent)
            target = tuple(Q(w, denominator) for w in weights)
            result = five_taxon_law(target)
            assert (result is not None) == expected
            if result is not None:
                assert sum(result.values()) == 1
                assert tuple(sum(w for edge, w in result.items() if split in edge)
                             for split in FIVE_SPLITS) == target
            checked += 1
    print(f"{checked} exact five-taxon flow characterization checks")


def check_intervals():
    alpha = Q(1, 60)
    for n in range(1, 21):
        for k in range(n + 1):
            lo, hi = interval_bracket(n, k, alpha)
            assert 0 <= lo <= Q(k, n) <= hi <= 1
            for p in (Q(j, 25) for j in range(26)):
                if accepted(n, k, p, alpha):
                    assert lo <= p <= hi
    print("230 exact count cases for the confidence interval brackets")


if __name__ == "__main__":
    check_mre()
    split_law_check()
    check_flows()
    check_intervals()
    check_audit()
