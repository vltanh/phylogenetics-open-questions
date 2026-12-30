#!/usr/bin/env python3
"""Independent exact tests. They supplement, and do not replace, the general proof."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product, permutations
from math import comb, prod
import json
from sequence import fasta, test, radius_ok, witness
from pathlib import Path
import random
from calibrate import calibrate_circle, verify_certificate, diagonals, cross


def subsets(items):
    items = tuple(items)
    for bits in range(1 << len(items)):
        yield frozenset(items[i] for i in range(len(items)) if bits >> i & 1)


def compatible(S, edges):
    return all(not ({i, j} <= S) for i, j in edges)


def rejection(A, edges):
    return not compatible(A, edges)


def maximal_sets(vertices, edges):
    return [S for S in subsets(vertices) if compatible(S, edges) and
            all(not compatible(S | {v}, edges) for v in set(vertices) - S)]


def graph_checks():
    structures = laws = 0
    for m in range(6):
        V = range(m)
        all_edges = tuple(combinations(V, 2))
        # Use a fixed subsample only at the largest graph size.
        masks = range(1 << len(all_edges)) if m <= 4 else range(0, 1 << len(all_edges), 13)
        for mask in masks:
            E = {e for k, e in enumerate(all_edges) if mask >> k & 1}
            maximal = maximal_sets(V, E)
            for S in maximal:
                for B in subsets(V):
                    assert rejection(S | B, E) == bool(B - S)
                    structures += 1
            # Independent Bernoulli exceedances with heterogeneous exact probabilities.
            p = [F(i + 1, 2 * m + 3) for i in V]
            pmf = {B: prod((p[i] if i in B else 1 - p[i] for i in V), start=F(1))
                   for B in subsets(V)}
            exact = max(sum((mass for B, mass in pmf.items() if rejection(B | S, E)), F(0))
                        for S in subsets(V) if compatible(S, E))
            envelope = max(1 - prod((1 - p[i] for i in set(V) - S), start=F(1))
                           for S in maximal)
            assert exact == envelope
            # A dependent noise law, assigning unequal mass to all activation sets.
            pmf2 = {B: F(1 + sum(1 << i for i in B)) for B in subsets(V)}
            normalizer = sum(pmf2.values(), F(0))
            pmf2 = {B: mass / normalizer for B, mass in pmf2.items()}
            exact2 = max(sum((mass for B, mass in pmf2.items() if rejection(B | S, E)), F(0))
                         for S in subsets(V) if compatible(S, E))
            envelope2 = max(sum((mass for B, mass in pmf2.items() if B - S), F(0))
                            for S in maximal)
            assert exact2 == envelope2
            laws += 2
    return structures, laws


@lru_cache(None)
def triangulations(i, j):
    if j == i + 1:
        return (frozenset(),)
    return tuple(frozenset({(i, j)}) | L | R
                 for k in range(i + 1, j)
                 for L in triangulations(i, k)
                 for R in triangulations(k, j))


def circle_checks():
    rng = random.Random(20053)
    structures = calibrations = 0
    for n in range(3, 10):
        D = diagonals(n)
        trees = [T & set(D) for T in triangulations(0, n - 1)]
        assert len(trees) == comb(2 * (n - 2), n - 2) // (n - 1)
        for T in trees:
            assert len(T) == n - 3
            assert all(not cross(a, b) for a in T for b in T)
            assert all(any(cross(a, b) for a in T) for b in set(D) - T)
            structures += 1
        if n <= 7:
            brute = set(maximal_sets(D, {tuple((a, b)) for a, b in combinations(D, 2) if cross(a, b)}))
            assert set(trees) == brute
        for rep in range(20):
            q = {e: F(rng.randrange(1, 20), 20) for e in D}
            result = calibrate_circle(n, q)
            assert verify_certificate(n, q, result)
            expected = min(prod((q[e] for e in D if e not in T), start=F(1)) for T in trees)
            assert result["outside_cdf"] == expected
            assert result["transitions"] == comb(n, 3)
            calibrations += 1
        q = {e: F(19, 20) for e in D}
        result = calibrate_circle(n, q)
        assert result["size"] == 1 - F(19, 20) ** ((n - 2) * (n - 3) // 2)
        for e in D:
            zero = q | {e: F(0)}
            result = calibrate_circle(n, zero)
            assert result["size"] == 1 and e not in result["support"]
            assert verify_certificate(n, zero, result)
        result["pivots"][0, n-1] = 0
        assert not verify_certificate(n, zero if D else q, result)
    return structures, calibrations


def path_counterexample():
    V = range(3)
    E = {(0, 1), (1, 2)}
    sets = maximal_sets(V, E)
    assert set(sets) == {frozenset({1}), frozenset({0, 2})}
    q = F(19, 20)
    correct = max(1 - q ** (3 - len(S)) for S in sets)
    incorrect_maximum_size = 1 - q
    assert correct == F(39, 400) > incorrect_maximum_size


def binary_likelihood_checks():
    def pmf(w):
        return F(3 ** (4 - sum(w)), 256)

    for t in (F(1, 4), F(1, 31), F(1, 100)):
        for u in (F(0), t*t/2, t*t):
            changed = {}
            for a, b, c, d in product(range(2), repeat=4):
                w = (a, b, c, d)
                bd = pmf((a, 1-b, c, 1-d))
                cd = pmf((a, b, 1-c, 1-d))
                bc = pmf((a, 1-b, 1-c, d))
                changed[w] = (1-2*t+u)*pmf(w) + (t-u)*(bd+cd) + u*bc
                assert changed[w] >= pmf(w)/2
            assert sum(changed.values()) == 1
            for i, j in combinations(range(4), 2):
                mean = sum((-1)**(w[i]+w[j])*p for w, p in changed.items())
                assert mean == (1-4*(t-u) if i+j == 3 else 1-2*t)/4
            chi = (104*t*t - 160*t*u + 96*u*u) / 9
            assert sum(p*p/pmf(w) for w, p in changed.items()) == 1 + chi
            assert sum(pmf(w)**2/p for w, p in changed.items()) <= 1 + 2*chi


def split_checks():
    # Index cuts by the side avoiding the last taxon. Ignore singleton sides.
    taxa = range(5)
    cuts = [s for s in subsets(taxa[:-1]) if 1 < len(s) < len(taxa)-1]
    for family in subsets(cuts):
        compatible = not any(a & b and a - b and b - a for a, b in combinations(family, 2))

        def mean(i, j):
            return F(2, 3)**sum((i in side) != (j in side) for side in family)

        tied = weak = True
        for quartet in combinations(taxa, 4):
            a, b, c, d = quartet
            parts = ((a, b, c, d), (a, c, b, d), (a, d, b, c))
            weak &= not all(any((i in side) == (j in side) != (k in side) == (l in side)
                                for side in family) for i, j, k, l in parts)
            products = sorted(mean(i, j)*mean(k, l) for i, j, k, l in parts)
            tied &= products[0] == products[1]
        if weak:
            assert compatible == tied


def quartet_checks():
    # Enumerate the Jukes-Cantor perturbations by addition modulo four.
    def weight(x, q):
        return (q if x == 0 else 0) + (1 - q)/4

    means = {pair: F(0) for pair in combinations(range(4), 2)}
    mass = 0
    for inside in ((1, 3), (2, 3)):
        for x in product(range(4), repeat=5):
            p = weight(x[4], F(1, 25))/2 * prod(weight(i, F(19, 20)) for i in x[:4])
            mass += p
            state = [(x[i] + (x[4] if i in inside else 0)) % 4 for i in range(4)]
            for i, j in means:
                means[i, j] += p * (1 if state[i] == state[j] else F(-1, 3))
    assert mass == 1
    assert all(p == F(361 if i+j == 3 else 4693, 10000) for (i, j), p in means.items())
    for order in permutations(range(4)):
        assert witness(means, order, F(1, 5))
        assert not witness(means, order, F(1083, 5000))
    assert radius_ok(F(3, 20), 600, 32, F(1, 20))
    assert radius_ok(F(3, 20), 600, 12, F(1, 50))
    records = fasta(Path(__file__).with_name("mixture.fasta"))
    result = test(records, width=F(1, 10))
    assert result["witness"] == {"low_pairing": [["A", "D"], ["B", "C"]],
                                 "upper": "793/40500", "lower_for_both_others": "27547/202500"}
    assert test(records)["reject"]
    assert not test({k: "G"*600 for k in records})["reject"]
    binary = {k: row * 600 for k, row in zip("ABCD", ("00", "01", "10", "11"))}
    # Each candidate comparison has a low product touching zero after clipping.
    assert not test(binary, "01")["reject"]
    positive = {k: row + "0"*1200 for k, row in binary.items()}
    assert test(positive, "01")["reject"]
    for bad in ({"A": "A"}, records | {"B": "A"}, records | {"B": "-"*600}):
        try:
            test(bad)
        except ValueError:
            continue
        raise AssertionError("Invalid alignment accepted")
    try:
        test(records, width=F(1, 100))
    except ValueError:
        pass
    else:
        raise AssertionError("Uncertified width accepted")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    graph_checks()
    circle_checks()
    path_counterexample()
    binary_likelihood_checks()
    split_checks()
    quartet_checks()
    data = json.loads(Path(__file__).with_name("example.json").read_text())
    q = {tuple(map(int, k.split(","))): F(v) for k, v in data["cdf"].items()}
    result = calibrate_circle(data["n"], q)
    assert verify_certificate(data["n"], q, result)
    assert result["size"] == F(79, 250) and result["outside_cdf"] == F(171, 250)
    print("PASS graph envelopes, circle certificates, binary alternatives, DNA mixture and sequence tests")
