#!/usr/bin/env python3
"""Independent exact checks of the Fitch bridge and uniform sharp cutoffs.

No third-party packages. The numerical checks supplement the uniform proofs;
they are neither a Lean build nor a substitute for the proofs.
"""
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
import json


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


@lru_cache(None)
def path(n):
    return tuple(2**j * comb(n + 1 - j, j) for j in range((n + 1) // 2 + 1))


def forest(lengths):
    ans = [1]
    for n in lengths:
        ans = multiply(ans, path(n))
    return ans


def coefficient(p, k):
    return p[k] if 0 <= k < len(p) else 0


def nni_gap(sizes, k):
    p = forest([max(n - 2, 0) for n in sizes])
    return 2 * (coefficient(p, k - 1) - coefficient(p, k - 2))


def combine(a, b):
    sa, ka = a
    sb, kb = b
    overlap = sa & sb
    return (overlap if overlap else sa | sb), ka + kb + (not overlap)


@lru_cache(None)
def shapes(n):
    if n == 1:
        return ("x",)
    out = set()
    for k in range(1, n):
        for a in shapes(k):
            for b in shapes(n - k):
                out.add((a, b) if repr(a) <= repr(b) else (b, a))
    return tuple(sorted(out, key=repr))


@lru_cache(None)
def outcomes(t):
    if t == "x":
        return ((1, 0), (2, 0))
    return tuple(combine(a, b) for a in outcomes(t[0]) for b in outcomes(t[1]))


def positive_compositions4(cap):
    for a in range(1, cap - 2):
        for b in range(1, cap - a - 1):
            for c in range(1, cap - a - b):
                for d in range(1, cap - a - b - c + 1):
                    yield a, b, c, d


def integer_partitions(n, low=1):
    if not n:
        yield ()
    for a in range(low, n + 1):
        for tail in integer_partitions(n - a, a):
            yield (a, *tail)


def main():
    report = {"fitch_root_configurations": 0, "tree_quartets": 0,
              "leaf_characters": 0, "linear_forest_graphs": 0,
              "forest_partitions": 0, "four_branch_size_patterns": 0,
              "sharp_family_parameters": 0}
    # The root-set table is checked independently with bit-set Fitch operations.
    for ss in product((1, 2, 3), repeat=4):
        a, b, c, d = [(s, 0) for s in ss]
        old = combine(combine(a, b), combine(c, d))[1]
        new = combine(combine(a, c), combine(b, d))[1]
        expected = int(ss in ((1, 1, 2, 2), (2, 2, 1, 1))) - int(
            ss in ((1, 2, 1, 2), (2, 1, 2, 1)))
        assert new - old == expected
        report["fitch_root_configurations"] += 1
    # All rooted binary shapes in all four branches through eleven total leaves.
    for sizes in positive_compositions4(11):
        n = sum(sizes)
        p = forest([max(m - 2, 0) for m in sizes])
        expected = [2 * (coefficient(p, k - 1) - coefficient(p, k - 2)) for k in range(n + 1)]
        for ts in product(*(shapes(m) for m in sizes)):
            actual = [0] * (n + 1)
            for a, b, c, d in product(*(outcomes(t) for t in ts)):
                old = combine(combine(a, b), combine(c, d))[1]
                new = combine(combine(a, c), combine(b, d))[1]
                actual[old] += new - old
                report["leaf_characters"] += 1
            assert actual == expected, (sizes, ts, actual, expected)
            report["tree_quartets"] += 1
    # Enumerate graph independent sets directly, for every deletion subgraph of
    # each path on at most nine vertices.
    for n in range(1, 10):
        for edges in range(1 << (n - 1)):
            lengths = []
            run = 1
            for e in range(n - 1):
                if (edges >> e) & 1:
                    run += 1
                else:
                    lengths.append(run)
                    run = 1
            lengths.append(run)
            observed = [0] * (n + 1)
            for mask in range(1 << n):
                if not ((mask & (mask >> 1)) & edges):
                    k = mask.bit_count()
                    observed[k] += 2**k
            predicted = forest(lengths)
            assert observed == predicted + [0] * (n + 1 - len(predicted))
            report["linear_forest_graphs"] += 1
    # Uniform theorem, including the stronger path lower bound, across every
    # partition (arbitrary numbers of components) through 24 vertices.
    for n in range(1, 25):
        q = path(n)
        for lengths in integer_partitions(n):
            p = forest(lengths)
            for j in range((n - 1) // 3 + 1):
                delta = coefficient(p, j + 1) - coefficient(p, j)
                base = coefficient(q, j + 1) - coefficient(q, j)
                assert delta >= base > 0
            report["forest_partitions"] += 1
    # Exact per-edge and cumulative support criteria, ordered sizes are irrelevant.
    for a in range(1, 49):
        for b in range(a, 49 - a):
            for c in range(b, 49 - a - b):
                for d in range(c, 49 - a - b - c):
                    sizes = a, b, c, d
                    n = sum(sizes)
                    p = forest([max(m - 2, 0) for m in sizes])
                    s = sum(m == 1 for m in sizes)
                    degree = sum((m - 1) // 2 for m in sizes)
                    assert len(p) - 1 == degree
                    running = 0
                    for k in range(n + 1):
                        running += nni_gap(sizes, k)
                        if k >= 2 and n + s >= 3 * k + 3:
                            assert nni_gap(sizes, k) > 0
                        if k >= 1:
                            assert running == 2 * coefficient(p, k - 1)
                            assert (running > 0) == (k - 1 <= degree)
                            if n >= 2 * k + 5:
                                assert running > 0
                    report["four_branch_size_patterns"] += 1
    for k in range(2, 201):
        sizes = (2, 2, 2, 3 * k - 4)
        j = k - 2
        catalan = comb(2 * j, j) // (j + 1)
        assert sum(sizes) == 3 * k + 2
        assert nni_gap(sizes, k) == -(2 ** (k - 1)) * catalan < 0
        cumulative_sizes = (2, 2, 2, 2 * k - 2)
        assert sum(cumulative_sizes) == 2 * k + 4
        p = forest([m - 2 for m in cumulative_sizes])
        assert 2 * coefficient(p, k - 1) == 0
        report["sharp_family_parameters"] += 1
    report["status"] = "passed"
    report["lean_compiled_by_this_check"] = False
    Path(__file__).with_name("verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
