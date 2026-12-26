"""Independent closed forms, count lumping, and constrained-history checks."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"code"))
from bridge import Epoch, conditional, probability, states, uniformization
from sample import sample


def dec(v):
    return Decimal(v.numerator)/Decimal(v.denominator)


def contains(interval,expected,tolerance=F(1,10**10)):
    lo,hi = interval
    assert dec(lo)<=expected<=dec(hi),(interval,expected)
    assert hi-lo<=tolerance*2


def count_projection_test(epoch,k):
    all_states=states(len(epoch.per_pair),k)
    idx={v:i for i,v in enumerate(all_states)}
    limit,rows=uniformization(epoch,k,all_states,idx)
    for i,values in enumerate(all_states):
        groups=[]
        text=iter(range(sum(values)))
        for number in values:
            groups.append([next(text) for _ in range(number)])
        out=Counter()
        for locus,group in enumerate(groups):
            for _,_ in combinations(group,2):
                q=list(values)
                q[locus]-=1
                out[idx[tuple(q)]]+=epoch.per_pair[locus]/limit
            for _ in group:
                for sink,m in enumerate(epoch.migration[locus]):
                    if m:
                        q=list(values)
                        q[locus]-=1
                        q[sink]+=1
                        out[idx[tuple(q)]]+=m/limit
        out[i]=1-sum(out.values())
        assert out==Counter(dict(rows[i]))
    return len(all_states)


def main():
    with localcontext() as ctx:
        ctx.prec=55
        one=Decimal(1)
        d=Decimal(3)/7
        first=Epoch(F(3,7),(F(1),),((F(0),),),(0,),(1,))
        p_two=one-(-d).exp()
        p_three=one-decimal_fraction(3,2)*(-d).exp()+decimal_fraction(1,2)*(-3*d).exp()
        contains(probability((2,),[first]),p_two)
        contains(probability((3,),[first]),p_three)
        forbidden=Epoch(F(0),(F(1),),((F(0),),),(0,),(1,))
        assert probability((2,),[forbidden])==(F(0),F(0))

        young=Epoch(F(3,7),(F(1),F(1)),((F(0),F(0)),(F(0),F(0))),(0,0),(1,None))
        older=Epoch(F(4,5),(F(2),),((F(0),),),(0,),(1,))
        nested=p_two*(one-(-Decimal(8)/5).exp())
        contains(probability((2,1),[young,older]),nested)

        forward=Epoch(F(3,4),(F(1),F(0)),((F(0),F(1,2)),(F(0),F(0))),(0,0),(1,None))
        forward_acceptance=one-(-Decimal(3)/2).exp()
        contains(probability((2,0),[forward]),forward_acceptance)
        end_two=lambda s:sum(s)==2
        contains(conditional((2,0),[forward],end_two),decimal_fraction(1,2))
        reverse=Epoch(F(3,4),(F(0),F(0)),((F(0),F(0)),(F(1,2),F(0))),(0,0),(1,None))
        contains(probability((1,1),[reverse]),(-Decimal(3)/8).exp())
        bidirectional=Epoch(F(2),(F(1),F(2),F(3)),((F(0),F(2),F(1)),
            (F(3),F(0),F(1)),(F(0),F(2),F(0))),(0,0,0),(1,1,None))
        rows=count_projection_test(bidirectional,5)

    coarse = Epoch(F(1,2),(F(1),),((F(0),),),(0,),(1,))
    history, lineages = sample((2,),[coarse],Random(0),F(3))
    assert history[0][2] == (1,) and len(lineages[0]) == 1

    rng=Random(3807)
    sampled=0
    two=0
    for _ in range(128):
        steps,lineages=sample((2,0),[forward],rng)
        (n,events,counts),=steps
        assert all(1<=slot<=n for slot,*_ in events) and counts[0]<=1
        assert sum(len(x) for x in lineages)==sum(counts)
        two+=sum(counts)==2
        sampled+=1
    assert 40<two<88
    for _ in range(32):
        steps,lineages=sample((1,1),[reverse],rng)
        n,events,counts=steps[0]
        assert not events and counts==(1,1)
        sampled+=1
    print(json.dumps({"known_formula_interval_checks":6,
                      "per_label_generator_projections":rows,
                      "sampled_founder_constraint_checks":sampled,
                      "two_entering_lineages_remaining_distinct":two,
                      "zero_duration_impossible_bound":True},indent=2))


def decimal_fraction(a,b):
    return Decimal(a)/b


if __name__=="__main__":
    main()
