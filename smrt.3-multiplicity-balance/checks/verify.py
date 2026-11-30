#!/usr/bin/env python3
"""Independent finite checks. This does not execute Lean or certify novelty."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import importlib.util
import json
import math
import random

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("pool", ROOT/"pool.py")
pool = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pool)
rng = random.Random(201003)


def average(p,x):
    return sum((a*b for a,b in zip(p,x)),F(0))


def compositions(n,k):
    if k == 1:
        yield (n,)
    else:
        for x in range(n+1):
            for tail in compositions(n-x,k-1):
                yield (x,)+tail


def tv_checks():
    cases = 0
    for size in (2,3):
        weights = [tuple(F(x,4) for x in p) for p in compositions(4,size)]
        for p,q in product(weights,repeat=2):
            delta = sum((max(x-y,F(0)) for x,y in zip(p,q)),F(0))
            assert delta == pool.total_variation(p,q)
            assert (delta == 0) == (p == q)
            for gamma,D in ((F(0),F(1)),(F(1,8),F(1,2)),(F(1,2),F(1)),(F(1),F(1))):
                margins = []
                for u in product((gamma,D),repeat=size):
                    margins.append(average(q,u)-average(p,[x-gamma for x in u]))
                bound = gamma-(D-gamma)*delta
                assert min(margins) == bound
                witness = [D if x>y else gamma for x,y in zip(p,q)]
                assert average(q,witness)-average(p,[x-gamma for x in witness]) == bound
                assert all(x>0 for x in margins) == (bound>0)
                cases += 1
    return cases


def count_checks():
    cases = 0
    for six in product(range(1,4),repeat=6):
        counts = {"A":six[:2],"B":six[2:4],"C":six[4:]}
        profiles = list(pool.pair_profiles(counts,[2,3]).values())
        balanced = all(p == profiles[0] for p in profiles)
        # Independent cross-minor test, not the implementation's anchor test.
        rank_one = all(counts[a][l]*counts[b][t] == counts[a][t]*counts[b][l]
                       for a,b in combinations(counts,2) for l,t in product(range(2),repeat=2))
        assert balanced == rank_one == pool.counts_are_separable(counts)
        cases += 1
    return cases


def physical_checks():
    cases = 0
    for _ in range(300):
        size = rng.randint(2,8)
        p = pool.normalize([rng.randint(0,20) for _ in range(size)])
        q = pool.normalize([rng.randint(0,20) for _ in range(size)])
        if p == q:
            continue
        delta = pool.total_variation(p,q)
        f = float(delta/3)
        rates = [2 if x>y else 1 for x,y in zip(p,q)]
        # Direct MSC formula, independently of the increment decomposition.
        baseline = [(1-math.exp(-h*math.log(2))/(1+h))/2 for h in rates]
        cross = [(1-math.exp(-h*(math.log(2)+f))/(1+h))/2 for h in rates]
        assert all(x<y for x,y in zip(baseline,cross))
        reversal = sum(float(x)*y for x,y in zip(p,baseline))-sum(float(x)*y for x,y in zip(q,cross))
        assert reversal+1e-13 >= float(delta/24)
        cases += 1
    return cases


def exact_reversal():
    with open(ROOT/"examples/reversal.json") as stream:
        e = json.load(stream)
    sister = list(map(F,e["within_locus_AB_mismatch"]))
    cross = list(map(F,e["within_locus_AC_BC_mismatch"]))
    assert all(x<y for x,y in zip(sister,cross))
    profiles = pool.pair_profiles(e["sample_counts"],[1,1])
    raw = {a+b:average(w,sister if a+b=="AB" else cross) for (a,b),w in profiles.items()}
    assert raw == {p:F(v) for p,v in e["raw_pair_pooled_mismatch"].items()}
    assert raw["AC"] < raw["BC"] < raw["AB"]
    assert sum(sister)/2 == F(5,12) < sum(cross)/2 == F(1733,4096)
    # Recover each rational correlation from exact exponent factors.
    corr_base = [F(1,4)/3,F(1,2)/2]
    corr_root = [corr_base[0]*F(15,16)**2,corr_base[1]*F(15,16)]
    assert [(1-c)/2 for c in corr_base] == sister
    assert [(1-c)/2 for c in corr_root] == cross
    return 1


def literal_tensor_checks():
    cases = 0
    for alphabet in ("01","ABC","ACGT"):
        for _ in range(100):
            samples = [[rng.choice(alphabet) for _ in range(rng.randint(1,6))] for _ in range(3)]
            actual = pool.tensor_column(*samples,alphabet)
            literal = {w:0 for w in product(alphabet,repeat=3)}
            for i,j,k in product(range(len(samples[0])),range(len(samples[1])),range(len(samples[2]))):
                literal[(samples[0][i],samples[1][j],samples[2][k])] += 1
            assert actual == literal
            score = {w:F(rng.randint(-7,7),rng.randint(1,7)) for w in literal}
            direct = sum((score[(a,b,c)] for a,b,c in product(*samples)),F(0))
            contracted = sum((score[w]*v for w,v in actual.items()),F(0))
            assert direct == contracted
            cases += 1
    return cases


def sequence_pooling_checks():
    cases = 0
    for _ in range(100):
        loci = []
        for l in range(rng.randint(1,4)):
            width = rng.randint(1,6)
            loci.append({"name":str(l),"sequences":{
                a:["".join(rng.choice("01") for _ in range(width)) for _ in range(rng.randint(1,4))]
                for a in "ABCD"}})
        for mode in ("all_individuals","equal_locus"):
            result = pool.analyse({"loci":loci},mode)
            for rec in result["triples"]:
                a,b,c = rec["species"]
                literal = {w:F(0) for w in product("01",repeat=3)}
                norm = F(0)
                for locus in loci:
                    seq = locus["sequences"]
                    width = len(seq[a][0])
                    scale = F(1) if mode == "all_individuals" else F(1,width*len(seq[a])*len(seq[b])*len(seq[c]))
                    for x,y,z in product(seq[a],seq[b],seq[c]):
                        for s in range(width):
                            literal[(x[s],y[s],z[s])] += scale
                            norm += scale
                literal = {"".join(w):v/norm for w,v in literal.items()}
                assert literal == rec["site_patterns"]
            cases += 1
    return cases


def concentration_checks():
    cases = 0
    for _ in range(100):
        size = rng.randint(1,6)
        weights = pool.normalize([rng.randint(1,5) for _ in range(size)])
        success = [F(rng.randint(6,9),10) for _ in range(size)]
        G = average(weights,[2*p-1 for p in success])
        failure = F(0)
        for signs in product((-1,1),repeat=size):
            mass = math.prod(p if x==1 else 1-p for p,x in zip(success,signs))
            if average(weights,signs) <= 0:
                failure += mass
        bound = math.exp(-float(G*G/(2*sum(w*w for w in weights))))
        assert float(failure) <= bound+1e-14
        cases += 1
    return cases


if __name__ == "__main__":
    report = {
        "sharp_TV_cases": tv_checks(),
        "count_profile_cases": count_checks(),
        "two_rate_MSC_checks": physical_checks(),
        "exact_rational_reversal": exact_reversal(),
        "literal_tensor_cases": literal_tensor_checks(),
        "sequence_pooling_cases": sequence_pooling_checks(),
        "independent_locus_tail_cases": concentration_checks(),
    }
    report["status"] = "passed; MSC exponentials and tail evaluations are numerical corroboration"
    print(json.dumps(report,indent=2))
