#!/usr/bin/env python3
"""Independent finite checks; none substitutes for the unrestricted proofs."""
from __future__ import annotations

import json
import random
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

from solver import (bitset, bits, closure_table, enumerate_decompositions, enumerate_decompositions_residual, optimize,
                    qkey, residual_index, weak_hierarchy, weak_hierarchy_via_closures)


def set_partitions(xs):
    """Literal set partitions, independent of the signature enumerator."""
    if not xs:
        yield ()
        return
    a, *rest = xs
    for P in set_partitions(rest):
        yield ((a,),) + P
        for i in range(len(P)):
            yield P[:i] + (tuple(sorted((a,) + P[i])),) + P[i+1:]


def brute_decompositions(C, degree):
    result = {}
    for V in C:
        accepted = set()
        for P in set_partitions(bits(V)):
            parts = tuple(sorted(bitset(A) for A in P))
            if 2 <= len(parts) < degree and all(A in C for A in parts):
                accepted.add(parts)
        if accepted:
            result[V] = accepted
    return result


@lru_cache(None)
def all_rooted_trees(xs, degree):
    if len(xs) == 1:
        return (xs[0],)
    out = []
    for P in set_partitions(list(xs)):
        if 2 <= len(P) < degree:
            for children in product(*(all_rooted_trees(tuple(A), degree) for A in P)):
                out.append(children)
    return tuple(out)


def literal_clusters(T):
    if isinstance(T, int):
        return 1 << T, {1 << T}
    pairs = [literal_clusters(t) for t in T]
    U = 0
    C = set()
    for A, D in pairs:
        U |= A
        C.update(D)
    C.add(U)
    return U, C


def literal_score(n, T, weights):
    _, C = literal_clusters(T)
    result = Fraction(0)
    for (a,b),(c,d) in weights:
        ab, cd = bitset((a,b)), bitset((c,d))
        if any((A & ab == ab and not A & cd) or (A & cd == cd and not A & ab) for A in C):
            result += weights[((a,b),(c,d))]
    return result


def cube_audit():
    allowed = []
    for mask in range(256):
        P = [p for p in range(8) if mask >> p & 1]
        if {p & 3 for p in P} != set(range(4)):
            continue
        if any(sum(p.bit_count() % 2 == parity for p in P) > 2 for parity in range(2)):
            continue
        funcs = (lambda a,b:0, lambda a,b:1, lambda a,b:a,
                 lambda a,b:1-a, lambda a,b:b, lambda a,b:1-b)
        good = [i for i,f in enumerate(funcs) if all((p >> 2) == f(p & 1, p >> 1 & 1) for p in P)]
        assert len(good) == 1
        allowed.append(mask)
    assert len(allowed) == 6
    return {"masks_checked": 256, "admissible_crossing_masks": allowed}


def residual_family_audit():
    counts = {}
    for n in range(2, 6):
        R = (1 << n)-1
        possible = [A for A in range(1, R) if not A & 1]
        accepted, largest = 0, 0
        for mask in range(1 << len(possible)):
            P = [A for i,A in enumerate(possible) if mask >> i & 1]
            C = P + [R ^ A for A in P]
            if not weak_hierarchy(C):
                continue
            accepted += 1
            largest = max(largest, len(P))
            assert len(P) <= 2 * n
            if any((A&B) and (A&~B&R) and (B&~A&R) and (R&~(A|B))
                   for A,B in combinations(P,2)):
                assert len(P) <= 2
        counts[n] = {"subfamilies_checked": 1 << len(possible), "accepted": accepted,
                     "largest_residual_list": largest}
    return counts


def family_audit(C, U, degree, totals):
    assert weak_hierarchy(C)
    H = closure_table(U, C)
    assert C <= set(H.values())
    totals["pair_generated_clusters"] += len(C)
    for R, P in residual_index(C).items():
        assert len(P) <= 2*R.bit_count()
        totals["residual_lists"] += 1
    generated, counters = enumerate_decompositions(U, C, degree)
    residual_generated, _ = enumerate_decompositions_residual(U, C, degree)
    expected = brute_decompositions(C, degree)
    assert residual_generated == expected
    import math
    q = degree
    for size, count in enumerate(counters["prefix_states"], start=1):
        bound = (q * q + 1) ** q * (size + 1) ** q
        assert count <= bound
        totals["prefix_families_checked"] += 1
    assert generated == expected, (U,C,degree,generated,expected)
    totals["families"] += 1
    totals["decompositions"] += sum(map(len, expected.values()))
    for r in range(4, degree):
        import math
        number = sum(len([P for P in ps if len(P)==r]) for ps in expected.values())
        assert number <= 2 * U.bit_count()**5 * math.comb(len(C),r-4)


def decomposition_audit():
    totals = Counter()
    # Every mandatory-singletons-and-universe family through four rooted taxa.
    for m in range(2, 5):
        U = ((1 << (m+1))-1)^1
        fixed = {U} | {1 << a for a in bits(U)}
        possible = [A << 1 for A in range(1, 1 << m) if A << 1 not in fixed]
        for choice in range(1 << len(possible)):
            C = fixed | {A for i,A in enumerate(possible) if choice >> i & 1}
            assert bool(weak_hierarchy_via_closures(U, C)) == weak_hierarchy(C)
            totals["recognition_families"] += 1
            if weak_hierarchy(C):
                family_audit(C,U,5,totals)
    rng = random.Random(20010129)
    # Arbitrary subfamilies of interval systems at larger sizes, preserving trivial splits.
    for m in range(5, 9):
        U = ((1 << (m+1))-1)^1
        fixed = {U} | {1 << a for a in bits(U)}
        intervals = {bitset(range(i,j+1)) for i in range(1,m+1) for j in range(i,m+1)}
        for trial in range(8):
            C = fixed | {A for A in intervals if trial==0 or rng.random()<0.65}
            family_audit(C,U,6 if m <= 7 else 5,totals)
    # Non-circular weak hierarchy, not covered by the original weak-split premise.
    example = {bitset(A) for A in ((1,),(2,),(3,),(4,),(1,2,3,4),(1,2),(1,3),(1,4))}
    family_audit(example,30,5,totals)
    assert weak_hierarchy(example)
    return dict(totals)


def objective_audit():
    rng = random.Random(20010501)
    totals = Counter()
    for n in range(4,8):
        U = ((1<<n)-1)^1
        fixed = {U} | {1<<a for a in bits(U)}
        allintervals = {bitset(range(i,j+1)) for i in range(1,n) for j in range(i,n)}
        for degree in (3,4,5,6):
            for trial in range(4):
                C = fixed | {A for A in allintervals if trial==0 or rng.random()<0.7}
                weights = {}
                for a,b,c,d in combinations(range(n),4):
                    for key in (qkey(a,b,c,d),qkey(a,c,b,d),qkey(a,d,b,c)):
                        weights[key] = Fraction(rng.randint(-7,11),rng.randint(1,5))
                possible = []
                for T in all_rooted_trees(tuple(range(1,n)),degree):
                    totals["literal_trees_considered"] += 1
                    _, CT = literal_clusters(T)
                    if CT <= C:
                        possible.append(literal_score(n,T,weights))
                        totals["feasible_literal_trees_scored"] += 1
                result = optimize(n,C,degree,weights)
                assert result["feasible"] == bool(possible)
                if possible:
                    assert Fraction(result["score"]) == max(possible), (n,degree,C,result,max(possible))
                    T = result["tree_with_outgroup"][1]
                    assert literal_clusters(T)[1] <= C
                    assert literal_score(n,T,weights) == max(possible)
                totals["signed_rational_profiles"] += 1
    return dict(totals)


def main():
    receipt = {"cube":cube_audit(),"residual_families":residual_family_audit(),
               "enumeration":decomposition_audit(),"objective":objective_audit(),
               "status":"passed; independent finite checks, not Lean compilation"}
    out = Path(__file__).with_name("verification.json")
    out.write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt,indent=2))


if __name__ == "__main__":
    main()
