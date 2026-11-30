#!/usr/bin/env python3
"""Independent finite checks; these do not compile or certify the Lean proof."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import importlib.util
import json
import re
import sys

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[1]


def rational_checks():
    ratios = [F(571, 570), F(1951, 1946), F(359, 358), F(250, 249)]
    assert all(a < b for a, b in zip(ratios, ratios[1:]))
    assert (10 * F(217, 10) + 33) / (10 * F(217, 10) + 32) == F(250, 249)
    assert (8 * F(202, 5) + 67) / (8 * F(202, 5) + 66) == F(1951, 1946)
    assert (12 * F(207, 10) + 39) / (12 * F(207, 10) + 38) == F(1437, 1432)
    assert (14 * F(207, 10) + 31) / (14 * F(207, 10) + 30) == F(1604, 1599)
    assert F(1437, 1432) < F(250, 249) and F(1604, 1599) < F(250, 249)
    trials = 0
    for degree, endpoint, hmax in [(4, F(250,249), F(217,10)), (3, F(1951,1946), F(202,5))]:
        for divisor in [2, 10, 1000, 10**8]:
            q = endpoint - (endpoint - 1) / divisor
            epsilon = ((250 - 249*q)/(4*(q+1)) if degree == 4 else
                       (1951 - 1946*q)/(20*(q+1)))
            assert epsilon > 0
            for h in [F(0), hmax/2, hmax]:
                A, B = ((10*h+32+2*epsilon, 10*h+33-2*epsilon) if degree == 4 else
                        (8*h+66+2*epsilon, 8*h+67-2*epsilon))
                t = (B-q*A)/(2*(q+1))
                assert t > 0 and q*(A+t) < B-t
                trials += 1
    q, r = F(1003,1000), F(250,249)
    eta = (r-q)/(2*(2*q+5*r))
    assert 0 < eta < F(1,5) and q*(1+2*eta)/(1-5*eta) < r
    return {"strict_margin_trials": trials, "ratios": [str(x) for x in ratios]}


def exact_steiner(n, terminals):
    """Dreyfus-Wagner subset DP on the full n-dimensional binary cube."""
    size = 1 << n
    dist = [[(u ^ v).bit_count() for v in range(size)] for u in range(size)]
    dp = {}
    for i, terminal in enumerate(terminals):
        dp[1 << i] = dist[terminal][:]
    for mask in range(1, 1 << len(terminals)):
        if mask in dp:
            continue
        merged = [10**6] * size
        sub = (mask - 1) & mask
        while sub:
            other = mask ^ sub
            if other and sub < other:
                merged = [min(x, a+b) for x, a, b in zip(merged, dp[sub], dp[other])]
            sub = (sub - 1) & mask
        dp[mask] = [min(merged[u] + dist[u][v] for u in range(size)) for v in range(size)]
    return min(dp[(1 << len(terminals))-1])


def incidence_checks():
    count = 0
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [edge for j, edge in enumerate(pairs) if mask >> j & 1]
            cover = min(s.bit_count() for s in range(1 << n)
                        if all((s >> u & 1) or (s >> v & 1) for u,v in edges))
            terminals = [0] + [(1 << u) | (1 << v) for u,v in edges]
            assert exact_steiner(n, terminals) == len(edges) + cover
            count += 1
    return {"all_simple_graphs_up_to_four_vertices": count,
            "method": "independent exact Steiner subset DP over the complete binary cube"}


def quartet_distribution(p):
    edges = [(0,4),(1,4),(4,5),(2,5),(3,5)]
    probabilities = [F(0)] * 16
    for state in range(64):
        term = F(1,2)
        for (u,v), pe in zip(edges,p):
            term *= pe if ((state >> u) ^ (state >> v)) & 1 else 1-pe
        probabilities[state & 15] += term
    assert sum(probabilities) == 1
    return probabilities


def smoothing_checks():
    points = list(product([F(0),F(1,2)], repeat=5))
    points += [tuple(F((i+j) % 5 + 1, 12) for i in range(5)) for j in range(5)]
    alignments = [(0,), (3,5,10), (0,15,3,12)]
    count = 0
    for p in points:
        original = quartet_distribution(p)
        for eta in [F(1,16),F(1,8)]:
            c = 1-4*eta
            smoothed = tuple(c*x+eta for x in p)
            assert all(0 < x < F(1,2) for x in smoothed)
            new = quartet_distribution(smoothed)
            for a,b in zip(original,new):
                assert b >= c**5*a
            for patterns in alignments:
                old_L = new_L = F(1)
                for pattern in patterns:
                    old_L *= original[pattern]
                    new_L *= new[pattern]
                assert new_L >= c**(5*len(patterns))*old_L
                count += 1
    return {"quartet_parameter_vectors": len(points), "alignment_smoothing_checks": count,
            "method": "exact rational sum over all 64 vertex-state assignments"}


def package_checks():
    spec = importlib.util.spec_from_file_location("sync", ROOT/"lean/scripts/sync_palomar.py")
    sync = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sync)
    for path, expected in sync.generated().items():
        assert path.read_text() == expected, path
    forbidden = re.compile(r"^\s*(?:axiom|constant)\b|\bsorry\b|\badmit\b", re.M)
    for path in (ROOT/"lean").rglob("*.lean"):
        if path.name != "Challenge.lean":
            assert not forbidden.search(path.read_text()), f"Proof hole or axiom in {path}"
    cmp = json.loads((ROOT/"lean/palomar/LikelihoodGap/comparator.json").read_text())
    assert len(cmp["theorem_names"]) == 13
    return {"palomar_targets": 13, "source_sync": True, "lean_compilation": "not run"}


if __name__ == "__main__":
    report = {"rational": rational_checks(), "incidence": incidence_checks(),
              "smoothing": smoothing_checks(), "package": package_checks()}
    print(json.dumps(report, indent=2))
