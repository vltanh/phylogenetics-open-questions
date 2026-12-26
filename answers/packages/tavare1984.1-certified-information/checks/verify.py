#!/usr/bin/env python3
"""Independent labelled-history verification and exact certificate checks."""
from __future__ import annotations

import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from pathlib import Path

from information import ZERO, add, multiply, scale, joint_rows, information
from information import tail_certificate, certified_information, strict_bounds


def history_row(n: int, theta: F, sites: int):
    """Enumerate literal labelled lineages, first mutations, and pair mergers.

    A lineage stores its descendant leaf bitmask and the still-unassigned
    descendant bitmask. First mutations backwards assign distinct allele
    types. All mutations, including those on already assigned lineages,
    count as segregating sites. No active-count recurrence is used here.
    """
    @lru_cache(None)
    def walk(lineages, remaining):
        i = len(lineages)
        if i == 1:
            return ((int(lineages[0][1] != 0), F(1), F(0)),) if remaining == 0 else ()
        result = {}
        den = theta + i - 1
        for a, b in combinations(range(i), 2):
            merged = (lineages[a][0] | lineages[b][0], lineages[a][1] | lineages[b][1])
            nxt = tuple(sorted([x for j, x in enumerate(lineages) if j not in (a, b)] + [merged]))
            factor = (F(2, i) / den, -F(2, i) / den**2)
            for k, p, q in walk(nxt, remaining):
                result[k] = add(result.get(k, ZERO), multiply(factor, (p, q)))
        if remaining:
            factor = (theta / (i * den), F(i - 1, i) / den**2)
            for a in range(i):
                count = int(lineages[a][1] != 0)
                nxt = tuple((total, 0 if j == a else alive)
                            for j, (total, alive) in enumerate(lineages))
                for k, p, q in walk(nxt, remaining - 1):
                    result[k + count] = add(result.get(k + count, ZERO), multiply(factor, (p, q)))
        return tuple((k, p, q) for k, (p, q) in sorted(result.items()))

    dist = {k: (p, q) for k, p, q in walk(tuple((1 << i, 1 << i) for i in range(n)), sites)}
    return [dist.get(k, ZERO) for k in range(n + 1)]


def convolution_rows(n: int, theta: F, cap: int):
    """Multiply the independent geometric stage laws by convolution."""
    p = [ZERO] * (cap + 1)
    p[0] = (F(1), F(0))
    for j in range(1, n):
        q = theta / (theta + j)
        c = F(j) / (theta + j)
        stage = [(c*q**m, c*q**m * (F(m)/theta - F(m+1)/(theta+j)))
                 for m in range(cap + 1)]
        out = []
        for s in range(cap + 1):
            val = ZERO
            for m in range(s + 1):
                val = add(val, multiply(p[s-m], stage[m]))
            out.append(val)
        p = out
    return p


def verify():
    counters = {"labelled_history_rows": 0, "geometric_convolution_rows": 0,
                "cell_score_brackets": 0, "tail_information_checks": 0,
                "three_sample_identities": 0}
    for n in range(1, 6):
        for theta in [F(1, 3), F(1), F(3)]:
            rows = joint_rows(n, theta)
            for s in range(4):
                got = next(rows)
                expected = history_row(n, theta, s)
                assert got == expected, (n, theta, s, got, expected)
                counters["labelled_history_rows"] += 1
    for n in [1, 2, 3, 5, 8]:
        for theta in [F(1, 5), F(1), F(4)]:
            cap = 18
            rows = joint_rows(n, theta)
            independent = convolution_rows(n, theta, cap)
            c = sum((1/(theta+j) for j in range(1, n)), F(0))
            info_by_row = []
            for s in range(cap + 1):
                row = next(rows)
                marginal = (sum((p for p, _ in row), F(0)), sum((d for _, d in row), F(0)))
                assert marginal == independent[s]
                counters["geometric_convolution_rows"] += 1
                for p, d in row:
                    assert p >= 0 and -c*p <= d <= F(s)/theta*p
                    counters["cell_score_brackets"] += 1
                j = sum(map(information, row), F(0))
                q = information(marginal)
                assert 0 <= q <= j
                assert j <= marginal[0]*(c*c+F(s*s)/theta**2)
                info_by_row.append((j, j-q))
            for cutoff in [0, 2, 8]:
                bound = tail_certificate(n, theta, cutoff)
                for index in [0, 1]:
                    observed = sum((x[index] for x in info_by_row[cutoff+1:]), F(0))
                    assert observed <= bound
                    counters["tail_information_checks"] += 1
    for theta in [F(1, 100), F(1, 10), F(1, 3), F(1), F(3), F(10), F(100)]:
        rows = joint_rows(3, theta)
        next(rows); next(rows)
        row = next(rows)
        marginal = (sum((p for p, _ in row), F(0)),sum((q for _, q in row),F(0)))
        a, b = 5*theta**2+17*theta+15, 3*theta**2+9*theta+7
        conditional = row[2][0]/marginal[0]
        conditional_derivative = (row[2][1]*marginal[0]-row[2][0]*marginal[1])/marginal[0]**2
        expected_derivative = -2*(theta+2)*(3*theta+4)/(3*b*b)
        lower = 4*theta**2*(3*theta+4)**2 / ((theta+1)**4*(theta+2)*b*a*(2*theta+3))
        gain = sum(map(information,row),F(0))-information(marginal)
        assert conditional == a/(3*b)
        assert conditional_derivative == expected_derivative < 0
        assert gain == lower > 0
        counters["three_sample_identities"] += 1
    for args in [(0, F(1)), (2, F(0)), (3, F(-1))]:
        try:
            next(joint_rows(*args))
        except ValueError:
            pass
        else:
            raise AssertionError(("invalid input accepted", args))
    witnesses = []
    for n, theta in [(1,F(1)), (2,F(1,10)), (2,F(3)), (3,F(1,10)),
                     (3,F(1)), (4,F(1,2)), (4,F(2)), (5,F(1)), (6,F(1,3))]:
        b = strict_bounds(n, theta)
        assert (b["gain_over_sites"] > 0) == (n >= 3)
        assert (b["gain_over_alleles"] > 0) == (n >= 2)
        rows = joint_rows(n,theta)
        end = b.get("row",6)
        for s in range(end+2):
            row = next(rows)
            p, dp = row[n]
            q, dq = map(sum, zip(*row))
            if n >= 2 and s == n-1:
                allele_score = (n-1)/theta-sum(1/(theta+j) for j in range(1,n))
                assert p*(dp/p-allele_score)**2 >= b["gain_over_alleles"]
            if n <= 2:
                assert sum(map(information,row)) == information((q,dq))
            elif s >= end:
                conditional = (dp*q-dq*p)/(q*q)
                assert conditional >= b["conditional_derivative"] > 0
                assert sum(map(information,row))-information((q,dq)) >= q*conditional**2
                if s == end:
                    assert q*conditional**2 >= b["gain_over_sites"]
                    witnesses.append(dict(n=n,theta=str(theta),row=s))
    examples = []
    for n, theta in [(3, F(1, 10)), (3, F(1)), (5, F(1)), (10, F(1))]:
        cap = 0
        while tail_certificate(n, theta, cap) >= F(1, 10**8):
            cap += 1
        result = certified_information(n, theta, cap)
        examples.append({"n": n, "theta": str(theta), "cap": cap,
            "joint": [float(x) for x in result["joint"]],
            "sites": [float(x) for x in result["sites"]],
            "alleles": float(result["alleles"][0]),
            "gain_over_sites": [float(x) for x in result["gain_over_sites"]],
            "gain_over_alleles": [float(x) for x in result["gain_over_alleles"]],
            "tail_error_rational": str(result["tail_error"]),
            "tail_error": float(result["tail_error"])})
    return {"passed": True, "counts": counters, "examples": examples,
        "strict_witness_rows": witnesses,
        "method": "exact fractions; independent literal-lineage histories and geometric convolutions"}


if __name__ == "__main__":
    result = verify()
    destination = Path(__file__).with_name("verification.json")
    destination.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))
