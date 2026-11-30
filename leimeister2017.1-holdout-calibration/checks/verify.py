#!/usr/bin/env python3
"""Exact mathematical and implementation checks; these are not a proof of generality."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import random
import sys

from calibrate import calibrate, DNA_PAIRS, infer_product_background
from collect import collect, SCORE


def norm(xs):
    total = sum(xs)
    return [F(x, total) for x in xs]


def naive_collect(left, right, pattern, threshold, stride):
    answer, considered = Counter(), 0
    for first in left:
        for second in right:
            for i in range(0, len(first)-len(pattern)+1, stride):
                for j in range(0, len(second)-len(pattern)+1, stride):
                    pairs = [first[i+k]+second[j+k] for k in range(len(pattern))]
                    if any(pairs[k][0] != pairs[k][1] for k in range(len(pattern)) if pattern[k] == '1'):
                        continue
                    considered += 1
                    score = sum(SCORE[pairs[k]] for k in range(len(pattern)) if pattern[k] == '0')
                    if score > threshold:
                        reserved = [pairs[k] for k in range(len(pattern)) if pattern[k] == '?']
                        answer[tuple(reserved)] += 1
    return answer, considered


def check_collector():
    cases = 0
    words = [''.join(x) for x in product('AC', repeat=5)]
    for s, t in product(words, repeat=2):
        for pattern in ['1??0', '0?1?', '?00?']:
            for threshold in [-100, 0, 100]:
                assert collect([s], [t], pattern, threshold) == naive_collect([s], [t], pattern, threshold, 1)
                cases += 1
    rng = random.Random(27183)
    for _ in range(100):
        left = [''.join(rng.choices('ACGT', k=rng.randrange(3,14))) for _ in range(2)]
        right = [''.join(rng.choices('ACGT', k=rng.randrange(3,14))) for _ in range(3)]
        pattern = rng.choice(['1100??','?01?0','1??0'])
        threshold = rng.choice([-200,0,100])
        stride = rng.choice([1,2,3])
        assert collect(left,right,pattern,threshold,stride) == naive_collect(left,right,pattern,threshold,stride)
        cases += 1
    try:
        collect(['ANC'],['AAC'],'0??')
    except ValueError:
        pass
    else:
        raise AssertionError('ambiguous probe accepted')
    return cases


def check_literal_laws():
    # Independently enumerate every complete short word; no compressed mixture
    # formula is used to construct the observations passed to calibrate().
    laws = [(norm([1,2,4]),norm([4,2,1])), (norm([0,1,4]),norm([3,1,0])),
            (norm([1,2,3,4]),norm([4,3,2,1]))]
    models, recovered = 0, 0
    for ps,qs in laws:
        alphabet = tuple(str(i) for i in range(len(ps)))
        P, Q = dict(zip(alphabet,ps)),dict(zip(alphabet,qs))
        n = len(alphabet)
        for keep_bits in product([0,1],repeat=n):
            if not any(keep_bits):
                continue
            keep = dict(zip(alphabet,keep_bits))
            for prior in [F(1,9),F(2,3),F(1)]:
                observed = Counter()
                hmass = F(0)
                for z,x,y in product(alphabet,repeat=3):
                    hs = prior * P[z] * P[x] * P[y] * keep[z]
                    bs = (1-prior) * Q[z] * Q[x] * Q[y] * keep[z]
                    observed[x,y] += hs + bs
                    hmass += hs
                total = sum(observed.values())
                models += 1
                if total == 0 or hmass == 0:
                    continue
                for a in alphabet:
                    if P[a] == Q[a]:
                        continue
                    result = calibrate(observed,Q,(a,))
                    assert result['law'] == P
                    assert result['signal_fraction'] == hmass/total
                    assert result['physical_law'] and result['physical_fraction']
                    recovered += n
    # DNA specialization: the whole pair table is affine in match probability.
    def dna(p):
        return {x: p/4 if x[0] == x[1] else (1-p)/12 for x in DNA_PAIRS}
    for p in [F(0),F(1,4),F(1,2),F(3,4),F(1)]:
        law = dna(p)
        assert sum(law.values()) == 1 and all(v >= 0 for v in law.values())
        assert sum(law[x] for x in law if x[0] == x[1]) == p
    assert all((dna(F(3,4))[x]+dna(F(1,4))[x])/2 == dna(F(1,2))[x] for x in DNA_PAIRS)
    return models,recovered


def check_stability():
    count=0
    for p,r,q,s in product([F(0),F(1,4),F(1,2),F(3,4),F(1)],repeat=4):
        for lam in [F(1,7),F(1,2),F(1)]:
            mx=lam*p+(1-lam)*q
            ma=lam*r+(1-lam)*s
            c=lam*p*r+(1-lam)*q*s
            assert c-s*mx==p*(ma-s)
            eps=F(1,100)
            for ex,ea,ec in product([-eps,F(0),eps],repeat=3):
                hx,ha,hc=mx+ex,ma+ea,c+ec
                if ha==s:
                    continue
                estimate=(hc-s*hx)/(ha-s)
                error=(ec-s*ex-p*ea)/(ha-s)
                assert estimate-p==error
                assert abs(error) <= (abs(ec)+abs(s)*abs(ex)+abs(p)*abs(ea))/abs(ha-s)
                assert abs(error) <= (2+s)*eps/abs(ha-s)
                count+=1
    return count


def check_boundaries():
    retained = [(x,y,F(1,4)) for x,y in product([0,1],repeat=2) if x==y]
    t = sum(w for x,y,w in retained)
    mx = sum(x*w for x,y,w in retained)/t
    ma = sum(y*w for x,y,w in retained)/t
    c = sum(x*y*w for x,y,w in retained)/t
    assert t==F(1,2) and mx==ma==c==F(1,2)
    assert (c-F(1,4)*mx)/(ma-F(1,4))==F(3,2)
    q={'0':F(1,2),'1':F(1,2)}
    for weights in [{}, {(a,b):q[a]*q[b] for a,b in product(q,repeat=2)}]:
        try:
            calibrate(weights,q,('0',))
        except ValueError:
            pass
        else:
            raise AssertionError('singular/no-data model accepted')
    return 3


def check_unknown_composition():
    models,recovered,bounds=0,0,0
    for counts in [[1+i for i in range(16)],
                   [4 if x[0]==x[1] else 1 for x in DNA_PAIRS],
                   [0,1,2,3,2,1,0,4,3,2,1,1,4,0,2,1]]:
        P=dict(zip(DNA_PAIRS,norm(counts)))
        rows={a:sum(P[a+b] for b in 'ACGT') for a in 'ACGT'}
        cols={b:sum(P[a+b] for a in 'ACGT') for b in 'ACGT'}
        Q={a+b:rows[a]*cols[b] for a in 'ACGT' for b in 'ACGT'}
        for prior in [F(1,9),F(2,3),F(1)]:
            # Separate literal selector coordinate, then the two reserved pairs.
            observed=Counter()
            for z,x,y in product(DNA_PAIRS,repeat=3):
                keep=F(1) if z[0]==z[1] else F(1,3)
                observed[x,y]+=keep*(prior*P[z]*P[x]*P[y]+(1-prior)*Q[z]*Q[x]*Q[y])
            inferred=infer_product_background(observed)
            assert inferred==Q
            for a in DNA_PAIRS:
                if P[a]!=Q[a]:
                    assert calibrate(observed,inferred,(a,))['law']==P
                    recovered+=len(P)
            models+=1
    # A different-composition model demonstrates why common margins matter.
    P={x:F(1) if x=='AA' else F(0) for x in DNA_PAIRS}
    Q={x:F(1,16) for x in DNA_PAIRS}
    obs={(x,y):(P[x]*P[y]+Q[x]*Q[y])/2 for x,y in product(DNA_PAIRS,repeat=2)}
    assert infer_product_background(obs)!=Q
    eps=F(1,100)
    for p,r,q,s in product([F(0),F(1,4),F(3,4),F(1)],repeat=4):
        lam=F(1,3);mx=lam*p+(1-lam)*q;ma=lam*r+(1-lam)*s;c=lam*p*r+(1-lam)*q*s
        for dx,da,dc,dq in product([-eps,F(0),eps],repeat=4):
            hx,ha,hc,hq=mx+dx,ma+da,c+dc,s+dq
            if not 0<=hx<=1 or ha==hq:continue
            err=(hc-hq*hx)/(ha-hq)-p
            assert err==(dc-s*dx-p*da+dq*(p-hx))/(ha-hq)
            assert abs(err)<=(3*eps+abs(dq))/abs(ha-hq)
            bounds+=1
    return models,recovered,bounds


def main():
    models,recovered=check_literal_laws()
    unknown_models,unknown_cells,unknown_bounds=check_unknown_composition()
    receipt={"literal_short_word_models":models,"recovered_full_law_cells":recovered,
             "collector_vs_independent_bruteforce":check_collector(),
             "exact_perturbation_cases":check_stability(),"boundary_cases":check_boundaries(),
             "unknown_composition_literal_models":unknown_models,
             "unknown_composition_recovered_cells":unknown_cells,
             "unknown_background_perturbation_cases":unknown_bounds,
             "arithmetic":"Python fractions.Fraction", "lean_compiled":False,
             "meaning":"finite independent checks support but do not replace the proofs"}
    out=Path(__file__).with_name('verification.json')
    out.write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    print(json.dumps(receipt,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
