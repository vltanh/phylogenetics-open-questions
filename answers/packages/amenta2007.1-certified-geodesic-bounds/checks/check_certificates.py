#!/usr/bin/env python3
"""Independent small-tree geodesic enumeration and certificate rejection checks.

The reference calculation enumerates all proper supports, without using the
flow solver or its prepare/compatibility functions. It is computational evidence
for the prototype, separate from the arbitrary-size mathematical proof.
"""
from copy import deepcopy
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
import random

from certified_bounds import compute, sqrt_bracket, verify_certificate


def dec(q):
    q = Fraction(q)
    return Decimal(q.numerator) / Decimal(q.denominator)


def compatible(a, b, universe, mode):
    if mode == "rooted":
        return not (a & b) or a <= b or b <= a
    return any(not c for c in (a & b, a - b, b - a, universe - (a | b)))


def canonical(side, universe, mode):
    side = frozenset(side)
    if mode == "rooted":
        return side
    complement = universe - side
    return min((side, complement), key=lambda s: (len(s), tuple(sorted(s))))


def ordered_partitions(items, count):
    for labels in product(range(count), repeat=len(items)):
        if len(set(labels)) == count:
            yield [[x for x, i in zip(items, labels) if i == j] for j in range(count)]


def reference_distance(problem):
    universe = frozenset(problem["taxa"])
    mode = problem.get("mode", "unrooted")
    left = {canonical(e["side"], universe, mode): Fraction(e["length"])
            for e in problem["left"]}
    right = {canonical(e["side"], universe, mode): Fraction(e["length"])
             for e in problem["right"]}
    shared = set(left) & set(right)
    free = shared | {a for a in left if all(compatible(a, b, universe, mode) for b in right)}
    free |= {b for b in right if all(compatible(a, b, universe, mode) for a in left)}
    c = sum(((left.get(e, 0) - right.get(e, 0)) ** 2 for e in free), Fraction(0))
    aa = [e for e in left if e not in free]
    bb = [e for e in right if e not in free]
    if not aa and not bb:
        return dec(c).sqrt()
    best = None
    for k in range(1, min(len(aa), len(bb)) + 1):
        for ap in ordered_partitions(aa, k):
            asq = [sum((left[e] ** 2 for e in g), Fraction(0)) for g in ap]
            for bp in ordered_partitions(bb, k):
                bsq = [sum((right[e] ** 2 for e in g), Fraction(0)) for g in bp]
                if any(asq[i] * bsq[i + 1] > asq[i + 1] * bsq[i] for i in range(k - 1)):
                    continue
                if any(not compatible(a, b, universe, mode)
                       for i in range(k) for j in range(i) for a in ap[i] for b in bp[j]):
                    continue
                d2 = dec(c) + sum((dec(a) + dec(b) + 2 * dec(a * b).sqrt()
                                  for a, b in zip(asq, bsq)), Decimal(0))
                if best is None or d2 < best:
                    best = d2
    assert best is not None
    return best.sqrt()


def random_tree(taxa, mode, rng, prefix):
    # Root an unrooted tree at taxa[0]; generate the remaining binary hierarchy.
    active = [frozenset([t]) for t in (taxa if mode == "rooted" else taxa[1:])]
    clusters = []
    while len(active) > 1:
        i, j = sorted(rng.sample(range(len(active)), 2), reverse=True)
        c = active.pop(i) | active.pop(j)
        active.append(c)
        if len(active) > 1:
            clusters.append(c)
    return [{"id": prefix + str(i), "side": sorted(c),
             "length": str(Fraction(rng.randint(1, 7), rng.randint(1, 3)))}
            for i, c in enumerate(clusters)]


def must_reject(problem, result):
    try:
        verify_certificate(problem, result)
    except (ValueError, TypeError, KeyError):
        return
    raise AssertionError("Corrupted certificate was accepted")


def main():
    rng = random.Random(200702008)
    count = 0
    with localcontext() as ctx:
        ctx.prec = 90
        for mode, sizes in [("unrooted", [4, 5, 6]), ("rooted", [3, 4, 5])]:
            for n in sizes:
                taxa = [str(i) for i in range(n)]
                for _ in range(24):
                    problem = {"taxa": taxa, "mode": mode,
                               "left": random_tree(taxa, mode, rng, "l"),
                               "right": random_tree(taxa, mode, rng, "r")}
                    reference = reference_distance(problem)
                    previous_lower = Decimal(-1)
                    for budget in [0, 1, 2, None]:
                        result = compute(problem, budget, 30)
                        bounds = verify_certificate(problem, result)
                        lo, hi = Decimal(bounds["distance_lower"]), Decimal(bounds["distance_upper"])
                        tolerance = Decimal("1e-70")
                        assert lo <= reference + tolerance <= hi + 2 * tolerance, (problem, budget, bounds, reference)
                        assert previous_lower <= lo
                        previous_lower = lo
                        if bounds["exact_symbolic_distance"]:
                            assert hi - lo <= Decimal("1e-29")
                        count += 1
                    damaged = deepcopy(result)
                    damaged["bounds"]["distance_upper"] = "0"
                    must_reject(problem, damaged)
        # One nontrivial proper-support path with unequal ratios and independent moves.
        # Disjoint rooted components give two independent tripod factors.
        factor = {
            "taxa": list("abcdef"), "mode": "rooted",
            "left": [{"id": "ab", "side": list("ab"), "length": "1"},
                     {"id": "de", "side": list("de"), "length": "3"}],
            "right": [{"id": "ac", "side": list("ac"), "length": "2"},
                      {"id": "df", "side": list("df"), "length": "1"}],
            "support": [{"left": ["ab"], "right": ["ac"]},
                        {"left": ["de"], "right": ["df"]}],
        }
        r = compute(factor)
        assert r["bounds"]["distance_lower"] == "5.00000000000000000000"
        assert r["bounds"]["distance_upper"] == "5.00000000000000000000"
        damaged = deepcopy(r)
        damaged["certificate"]["blocks"][0]["flow"][0][2] = "2"
        must_reject(factor, damaged)
        damaged = deepcopy(r)
        damaged["certificate"]["blocks"].reverse()
        must_reject(factor, damaged)
        damaged = deepcopy(r)
        damaged["certificate"]["free_squared"] = "1"
        must_reject(factor, damaged)
        # Same topology, absent coordinates, zero distance, and free pendant edges.
        empty = {"taxa": list("abcd"), "left": [], "right": []}
        assert compute(empty)["bounds"]["distance_upper"] == "0.00000000000000000000"
        same = {"taxa": list("abcd"),
                "left": [{"id": "x", "side": list("ab"), "length": "1"}],
                "right": [{"id": "y", "side": list("cd"), "length": "4"}]}
        assert compute(same)["bounds"]["distance_lower"] == "3.00000000000000000000"
        for digits in (0, 1, 12, 50, 200):
            for q in (Fraction(0), Fraction(1), Fraction(2), Fraction(4, 9), Fraction(1, 10**90)):
                lo, hi = sqrt_bracket(q, digits)
                assert lo * lo <= q <= hi * hi
                assert hi - lo <= Fraction(1, 10**digits)
    print(f"PASS: {count} certificates against exhaustive proper-support geodesics; "
          "non-cone exact fixture, malformed-certificate rejection, and rational root enclosures.")


if __name__ == "__main__":
    main()
