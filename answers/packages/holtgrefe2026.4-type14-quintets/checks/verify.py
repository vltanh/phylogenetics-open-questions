"""Check the two directions against exact weighted graph switchings."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
from random import Random
import sys
import json

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from type14 import (BOTTOM, SWITCHES, decode_quintet, distribution, restricted_family,
                     sextet_witness, signature, switched_edges)


def complement(p):
    return tuple(1 - x for x in p)


def layout_checks():
    checks = 0
    mixed = tuple(s for s in SWITCHES if 0 < sum(s) < 3)
    for order in permutations(("a1", "a2", "a3")):
        tiny = order[:2]
        for s in mixed:
            reverse = tuple(1 - x for x in s)
            assert signature(tiny, s, tiny + BOTTOM) == signature(tiny[::-1], reverse, tiny + BOTTOM)
            checks += 1
        assert len(distribution(tiny, (F(1, 2),) * 3, tiny + BOTTOM)) == 8
        for bits in SWITCHES:
            expected = ("reference" if bits in ((0, 0, 0), (1, 1, 1)) else "undecided")
            assert sextet_witness(order, signature(order, bits, order + BOTTOM)) == expected
            if expected == "reference":
                assert sextet_witness(order, signature(order[::-1], bits, order + BOTTOM)) == "reversed"
            checks += 1
        for arity in (4, 5):
            for taxa in combinations(order + BOTTOM, arity):
                if set(BOTTOM) <= set(taxa):
                    continue
                for s in SWITCHES:
                    reverse = tuple(1 - x for x in s)
                    assert signature(order, s, taxa) == signature(order[::-1], reverse, taxa)
                    checks += 1
    return checks


def marginal_and_weight_checks():
    top = ("a1", "a2")
    p_grid = list(product((F(1, 5), F(1, 3), F(1, 2), F(2, 3), F(4, 5)), repeat=3))
    balance_count = 0
    positive_checks = 0
    right_laws = {p: (restricted_family(top[::-1], p, 4),
                      distribution(top[::-1], p, top + BOTTOM)) for p in p_grid}
    for p in p_grid:
        plus, minus = prod(p), prod(complement(p))
        q = complement(p)
        left_four = restricted_family(top, p, 4)
        left_five = distribution(top, p, top + BOTTOM)
        direct_five = right_laws[q][1]
        assert F(1, 2) * sum(abs(w - direct_five[t]) for t, w in left_five.items()) == abs(plus - minus)
        assert decode_quintet(*top, left_five) == ("ambiguous" if plus == minus else "reference", p)
        flipped, inferred = decode_quintet(*top, direct_five)
        if plus == minus:
            assert flipped == "ambiguous" and inferred == p
            balance_count += 1
        else:
            assert (flipped, inferred) == ("reversed", q)
        for alternate, (right_four, right_five) in right_laws.items():
            same_quartet = alternate == q and plus == minus or len(set(p)) == 1 and alternate == p
            assert (left_four == right_four) == same_quartet
            assert (left_five == right_five) == (alternate == q and plus == minus)
            positive_checks += 1
        for big_top in (("a1", "a2", "a3"), ("a1", "a2", "a3", "a4")):
            for arity in (4, 5):
                assert (restricted_family(big_top, p, arity) ==
                        restricted_family(big_top[::-1], q, arity)) == (plus == minus)
            examine = big_top[:3]
            law = distribution(big_top, p, examine + BOTTOM)
            assert sum(mass for outcome, mass in law.items()
                       if sextet_witness(examine, outcome) == "reference") == plus + minus
    return len(p_grid), balance_count, positive_checks


def metric_checks():
    rng = Random(4174)
    reference = ("a1", "a2")
    for i in range(64):
        ordered = reference if i % 2 == 0 else reference[::-1]
        left = switched_edges(ordered, (1, 1, 1))
        right = switched_edges(ordered, (0, 0, 0))
        lengths = {tuple(sorted(e)): F(rng.randrange(1, 8), 11)
                   for e in sorted(set(left) | set(right))}

        def distance(edges, start, target):
            adjacent = {v: [] for e in edges for v in e}
            for u, v in edges:
                length = lengths[tuple(sorted((u, v)))]
                adjacent[u].append((v, length))
                adjacent[v].append((u, length))
            paths = [(start, None, F(0))]
            while paths:
                current, previous, total = paths.pop()
                if current == target:
                    return total
                for neighbor, length in adjacent[current]:
                    if neighbor != previous:
                        paths.append((neighbor, current, total + length))
            raise ValueError("Disconnected tree")

        first, second = (distance(graph, "a1", "b1") - distance(graph, "a2", "b1")
                         for graph in (left, right))
        separation = lengths[tuple(sorted(("port_a1", "port_a2")))]
        assert first - second == (-2 if i % 2 == 0 else 2) * separation
    return 64


if __name__ == "__main__":
    table = layout_checks()
    grid, balance, cross = marginal_and_weight_checks()
    print(json.dumps({"exact_switch_layout_checks": table, "inheritance_triples": grid,
                      "balanced_triples": balance, "cross_parameter_comparisons": cross,
                      "metric_contrasts": metric_checks()}, indent=2))
