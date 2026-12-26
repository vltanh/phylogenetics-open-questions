#!/usr/bin/env python3
"""Independent finite checks; these do not compile or certify Lean."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
from clade_calibrate import calibrate, hierarchy, score, sign_counts


def subsets(xs):
    xs = tuple(xs)
    return [frozenset(c) for n in range(len(xs)+1) for c in combinations(xs, n)]


@lru_cache(None)
def trees(taxa):
    if len(taxa) == 1:
        return (taxa[0],)
    answer = []
    anchor = taxa[0]
    for left in subsets(taxa):
        if not left or len(left) == len(taxa) or anchor not in left:
            continue
        right = frozenset(taxa) - left
        for a in trees(tuple(sorted(left))):
            for b in trees(tuple(sorted(right))):
                answer.append((a, b))
    return tuple(answer)


def as_json(tree):
    return tree if isinstance(tree, str) else [as_json(t) for t in tree]


def expanded(clades, blocks):
    return frozenset(frozenset().union(*(blocks[x] for x in D)) for D in clades)


def main():
    structural = 0
    block_checks = 0
    for n in range(3, 6):
        taxa = tuple("abcde"[:n])
        for tree in trees(taxa):
            _, H = hierarchy(as_json(tree))
            for A in subsets(taxa):
                if len(A) < 2 or len(A) == n:
                    continue
                for a, b in combinations(sorted(A), 2):
                    for C in subsets(frozenset(taxa) - A):
                        if not C:
                            continue
                        plus = [D for D in H if D-A == C and a in D and b not in D]
                        minus = [D for D in H if D-A == C and b in D and a not in D]
                        assert not (plus and minus)
                        assert all(D <= E or E <= D for D in plus for E in plus)
                        z = score(H, A, C, a, b)
                        assert abs(z) <= len(A)-1
                        old = sum(int(S | {a} | C in H) - int(S | {b} | C in H)
                                  for S in subsets(A-{a,b}))
                        assert old == z
                        structural += 1
            # Deliberately unequal descendant blocks; a has 3 descendants.
            blocks = {x: frozenset([x]) for x in taxa}
            blocks["a"] = frozenset(["a0", "a1", "a2"])
            A = blocks["a"] | blocks["b"]
            C = frozenset(["c"])
            Hx = expanded(H, blocks)
            swap = {x: ("b" if x == "a" else "a" if x == "b" else x) for x in taxa}
            Hs = frozenset(frozenset(swap[x] for x in D) for D in H)
            assert score(expanded(Hs, blocks), A, C, "a0", "b") == -score(Hx,A,C,"a0","b")
            block_checks += 1

    P = [("a","d","b","c"), ("a","b","c","d"), ("a","c","d","b")]
    Q = [("a","b","d","c"), ("a","c","b","d"), ("a","d","c","b")]
    def law(rows):
        result=[]
        for a,b,c,d in rows:
            _,H=hierarchy([[[a,b],c],d])
            result.append(H)
            result.append(frozenset(frozenset("c" if x=="a" else "a" if x=="c" else x for x in D) for D in H))
        return result
    PL,QL=law(P),law(Q)
    for D in subsets("abcd"):
        assert sum(D in H for H in PL)==sum(D in H for H in QL)
    zp=[score(H,frozenset("abc"),frozenset("d"),"a","c") for H in PL]
    zq=[score(H,frozenset("abc"),frozenset("d"),"a","c") for H in QL]
    assert sum(zp)==sum(zq)==0
    assert sum(x*x for x in zp)==8 and sum(x*x for x in zq)==4

    dp_cases=0
    rank_thresholds=0
    for n in range(6):
        for mags in product(range(4),repeat=n):
            brute=Counter(sum(s*a for s,a in zip(signs,mags)) for signs in product([-1,1],repeat=n))
            counts=sign_counts(mags)
            assert counts==brute
            assert sum(counts.values())==2**n
            assert sum(s*c for s,c in counts.items())==0
            assert sum(s*s*c for s,c in counts.items())==2**n*sum(a*a for a in mags)
            assert all(abs(s)<=sum(mags) for s in counts)
            tails={s:sum(c for t,c in counts.items() if abs(t)>=abs(s)) for s in counts}
            for k in range(2**n+1):
                assert sum(c for s,c in counts.items() if tails[s]<=k)<=k
                rank_thresholds+=1
            dp_cases+=1
    result=calibrate(json.loads(Path(__file__).with_name("example.json").read_text()))
    assert result["two_sided_exact_pvalue"]=={"numerator":1,"denominator":32}
    assert result["conditional_null_variance_of_mean"]=={"numerator":3,"denominator":8}
    print(json.dumps({"status":"passed", "structural_tree_invariant_checks":structural,
        "unequal_block_checks":block_checks, "same_marginal_four_taxon_laws":2,
        "exact_sign_dp_cases":dp_cases, "exact_rank_threshold_checks":rank_thresholds,
        "example_pvalue":"1/32", "lean_compilation":"not run"},indent=2))


if __name__=="__main__":
    main()
