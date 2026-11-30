#!/usr/bin/env python3
"""Independent latent-state enumeration and exact panel/counterexample checks."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json,time
from weights import *

def main():
    started=time.monotonic();counts={}
    grid=[Q(0),Q(1,5),Q(2,5),Q(3,4),Q(1)]
    signals=[Q(1,10),Q(1,4),Q(1,2),Q(3,4),Q(9,10),Q(19,20)]
    c=0
    for r,u,t,j in product(grid,signals,range(3),range(3)):
        assert observed(r,u,t,j)==formula(r,u,t,j);c+=1
    counts['channel_marginalizations']=c
    c=0
    for rs in ([Q(0)], [Q(2,5),Q(3,4)], [Q(0),Q(1),Q(3,4)], [Q(3,4),Q(2,5),Q(2,5)]):
        for calls in product(range(3),repeat=len(rs)):
            for u in (Q(1,4),Q(1,2),Q(19,20)):
                assert latent_likelihoods(rs,calls,u)==likelihoods(rs,calls,u);c+=1
    counts['full_latent_profile_laws']=c
    c=0
    for rs in ([Q(2,5)]*6,[Q(0),Q(2,5),Q(2,5),Q(0),Q(2,5)], [Q(1)]*5,[Q(0)]*4):
        ws=[Q(int(r>0)) for r in rs]
        assert portable_condition(rs,ws)
        for calls in product(range(3),repeat=len(rs)):
            score=[sum((w for w,j in zip(ws,calls) if j==t),Q(0)) for t in range(3)]
            for u in signals:
                assert winners(score)==winners(likelihoods(rs,calls,u));c+=1
    counts['portable_panel_decisions']=c
    # Protect the quantifier boundary: a single two-locus panel can be portable
    # despite unequal fidelities, so the theorem must quantify arbitrary repetitions.
    c=0
    for calls in product(range(3),repeat=2):
        for u in signals:
            rs=[Q(3,4),Q(2,5)];ws=[Q(2),Q(1)]
            score=[sum(w for w,j in zip(ws,calls) if j==t) for t in range(3)]
            assert winners(score)==winners(likelihoods(rs,calls,u));c+=1
    counts['fixed_two_locus_quantifier_guards']=c
    # Enumerate complete observed profiles, not merely the marginal gap formula.
    c=0
    for rs,ws in [([Q(3,4),Q(2,5),Q(2,5)],[Q(2),Q(1),Q(3)]),
                  ([Q(0),Q(1)],[Q(4),Q(2)]),
                  ([Q(0),Q(0)],[Q(1),Q(3)]),
                  ([Q(2,5),Q(3,4)],[Q(0),Q(0)])]:
        for u,t,s in product((Q(1,4),Q(1,2),Q(19,20)),range(3),range(3)):
            if s==t: continue
            mean=Q(0)
            for calls in product(range(3),repeat=len(rs)):
                gap=sum((w*(int(j==t)-int(j==s)) for w,j in zip(ws,calls)),Q(0))
                mean+=likelihoods(rs,calls,u)[t]*gap
            target=u*sum((w*r for w,r in zip(ws,rs)),Q(0))
            assert mean==target
            assert (mean>0)==any(w>0 and r>0 for w,r in zip(ws,rs))
            c+=1
    counts['full_profile_population_gap_checks']=c
    rs=[Q(3,4),Q(2,5),Q(2,5)];calls=[0,1,1]
    lo=likelihoods(rs,calls,Q(1,2));hi=likelihoods(rs,calls,Q(19,20))
    assert lo==[Q(28,675),Q(49,1080),Q(2,135)]
    assert hi==[Q(93217,2700000),Q(2783,84375),Q(22103,5400000)]
    assert winners(lo)==[1] and winners(hi)==[0]
    for numerator in range(1,100):
        u=Q(numerator,100);ls=likelihoods(rs,calls,u)
        assert ls[0]-ls[1]==u*(24*u*u-16*u-5)/900
    counts['crossing_polynomial_checks']=99
    returning=[Q(81,100),Q(2,5),Q(2,5)]
    for u,win in [(Q(1,20),0),(Q(1,4),1),(Q(3,4),0)]:
        assert winners(latent_likelihoods(returning,calls,u))==[win]
    counts['returning_winner_checks']=3
    for numerator in range(1,100):
        u=Q(numerator,100);ls=likelihoods(returning,calls,u)
        assert ls[0]-ls[1]==u*(648*u*u-400*u+25)/22500
    counts['returning_polynomial_checks']=99
    for k in range(65):
        p0=posterior([x**k for x in lo]);p1=posterior([x**k for x in hi])
        assert p0[1]==1/(1+Q(32,35)**k+Q(16,49)**k)
        assert p1[0]==1/(1+Q(89056,93217)**k+Q(22103,186434)**k)
        assert 1-p0[1]<=2*Q(32,35)**k
        assert 1-p1[0]<=2*Q(89056,93217)**k
    counts['exact_amplification_cases']=65
    intervals=[(Q(1,10),Q(1,5)),(Q(3,10),Q(2,5)),(Q(49,100),Q(51,100)),
               (Q(3,4),Q(19,25)),(Q(4,5),Q(9,10)),(Q(47,50),Q(24,25))]
    local=[]
    for a,b in intervals:
        entry=local_reversal(Q(3,4),Q(2,5),a+(b-a)/3,b-(b-a)/3)
        entry['containing_open_interval']=[str(a),str(b)]
        local.append(entry)
    result={'status':'passed','counts':counts,'local_interval_certificates':local,
            'arithmetic':'fractions.Fraction; Decimal proposes separators, exact powers certify them',
            'seconds':round(time.monotonic()-started,3),'lean_compiled':False}
    path=Path(__file__).with_name('verification.json');path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
