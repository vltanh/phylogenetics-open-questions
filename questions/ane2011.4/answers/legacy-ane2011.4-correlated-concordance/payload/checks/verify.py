#!/usr/bin/env python3
"""Independent literal refresh-mask enumeration and exact checks."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import importlib.util
import random

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("score", ROOT / "score.py")
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)


def rf(a, n):
    ans = F(1)
    for k in range(n): ans *= a + k
    return ans


def brute(trees, rates, alpha, A, clade, ac):
    mass, counts, mixture = F(0), defaultdict(F), defaultdict(F)
    for mask in product((0, 1), repeat=len(trees)-1):
        c = Counter({trees[0]:1})
        w = F(1)
        for i, refresh in enumerate(mask, start=1):
            if refresh:
                w *= 1-rates[i-1]
                c[trees[i]] += 1
            elif trees[i] != trees[i-1]:
                w = F(0)
                break
            else:
                w *= rates[i-1]
        if not w: continue
        for t, n in c.items(): w *= rf(alpha[t], n)
        total = sum(c.values())
        w /= rf(A, total)
        mass += w
        counts[total] += w
        a = sum(n for t,n in c.items() if t in clade)
        mixture[(a,total-a)] += w
    if not mass: return mass, None, None, None
    counts = {k:v/mass for k,v in counts.items()}
    mean = sum((v/mass * (ac+a)/(A+a+b) for (a,b),v in mixture.items()),F(0))
    second = sum((v/mass*rf(ac+a,2)/rf(A+a+b,2) for (a,b),v in mixture.items()),F(0))
    return mass, counts, mean, second


def main():
    checked = 0
    rng = random.Random(201104)
    for n in range(1,8):
        seqs = list(product("ABC", repeat=n)) if n <= 5 else [tuple(rng.choices("ABC",k=n)) for _ in range(150)]
        for seq in seqs:
            # Zeros and ones exercise independence, forced equality and impossible assignments.
            rates = [rng.choice([F(0),F(1),F(1,4),F(2,3),F(4,5)]) for _ in range(n-1)]
            alpha = {"A":F(1,2),"B":F(1,3),"C":F(1,4)}
            A, ac = F(2),F(3,4)
            result=mod.score(list(seq),rates,alpha,A,{"A"},ac)
            mass,counts,mean,second=brute(seq,rates,alpha,A,{"A"},ac)
            assert result["assignment_prior"]==mass
            assert result["refresh_count_posterior"]==counts
            if mass:
                assert result["clade_mean"]==mean
                assert result["clade_second_moment"]==second
                assert result["clade_variance"]>=0
                assert sum(x["weight"] for x in result["clade_posterior"]["beta_mixture"])==1
            else: assert result["clade_posterior"] is None
            checked+=1
    # Every sequence sums to one, for arbitrary inhomogeneous spacing/persistence.
    for n in range(1,7):
        rates=[F((i+1)%5,5) for i in range(n-1)]
        alpha={"A":F(1,2),"B":F(1,3),"C":F(1,4)}
        A=sum(alpha.values())
        assert sum(mod.score(list(s),rates,alpha,A)["assignment_prior"]
                   for s in product("ABC",repeat=n))==1
        checked+=1
    # Exact BCA limit with zero persistence.
    for n in range(1,9):
        seq=rng.choices("ABC",k=n); alpha={t:F(1,3) for t in "ABC"}
        counts=Counter(seq)
        expected=F(1)
        for t,c in counts.items(): expected*=rf(alpha[t],c)
        expected/=rf(F(1),n)
        assert mod.score(seq,[F(0)]*(n-1),alpha,F(1))["assignment_prior"]==expected
        checked+=1
    # A constant tree across fully persistent loci is one draw, regardless of length.
    for n in (1,2,5,20,100):
        r=mod.score(["A"]*n,[F(1)]*(n-1),{"A":F(1,3)},F(2))
        assert r["assignment_prior"]==F(1,6)
        assert r["refresh_count_posterior"]=={1:F(1)}
        checked+=1
    # Unvisited masses can be split arbitrarily without affecting any output.
    one=mod.score(["A","A","B"],[F(1,2),F(1,3)],{"A":F(1,4),"B":F(1,5)},F(1),{"A"},F(2,5))
    two=mod.score(["A","A","B"],[F(1,2),F(1,3)],{"A":F(1,4),"B":F(1,5),"X":F(1,100)},F(1),{"A","X"},F(2,5))
    assert one==two
    checked+=1
    # Empty/full clades are atoms, not beta distributions with a zero shape.
    for ac,clade,atom in [(F(0),set(),F(0)),(F(1),{"A"},F(1))]:
        r=mod.score(["A"],[ ],{"A":F(1,2)},F(1),clade,ac)
        assert r["clade_posterior"]=={"atom":atom}
        checked+=1
    # Arbitrary spacings compose by multiplying persistence.
    for _ in range(40):
        pi=[F(1,2),F(1,3),F(1,6)]; r=F(rng.randrange(6),5); s=F(rng.randrange(6),5)
        K=lambda p,x,y: p*int(x==y)+(1-p)*pi[y]
        for x in range(3):
            for z in range(3): assert sum(K(r,x,y)*K(s,y,z) for y in range(3))==K(r*s,x,z)
        checked+=1
    print(f"PASS: {checked} exact scenarios; brute-force masks, normalization, posterior moments, boundaries and semigroup")


if __name__ == "__main__": main()
