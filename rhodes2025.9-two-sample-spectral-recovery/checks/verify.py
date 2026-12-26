#!/usr/bin/env python3
"""Independent literal two-lineage transitions and exact reconstruction checks."""
from __future__ import annotations
from collections import defaultdict
from fractions import Fraction as Q
import json
import random

import sympy as sp
from spectral_decoder import recover_spectrum, decode_pair_ratios


def q2(n):
    return Q(2**n) if n >= 0 else Q(1,2**(-n))


def pair_law(g,r):
    return {("L","L"):g*g+r*g*(1-g),
            ("R","R"):(1-g)**2+r*g*(1-g),
            ("L","R"):(1-r)*g*(1-g),
            ("R","L"):(1-r)*g*(1-g)}


def run_events(events):
    """Build a dated DAG from events; enumerate its labelled-pair process.

    Edge e has rate (e+1)*log(2). Epoch lengths are chosen large enough for
    the exact Prony check. The genealogy density divided by log(2) is rational
    at integer times, so all probability and inverse checks are exact.
    """
    active={0}; state={(0,0):Q(1)}; birth={0:0}; death={}; amp={0:Q(1)}
    time=0; recovered={}; hybrid_count=0; checked_epochs=0; checked_pairs=0
    states=[]
    for event in events + [("finish",)]:
        W=len(active); duration=2*W+2
        sample=[sum(Q(e+1)*state[e,e]*q2(-(e+1)*(1+j)) for e in active)
                for j in range(2*W+1)]
        spectrum=recover_spectrum(sample,W)
        truth=sorted((Q(1,2**(e+1)),Q(e+1)*state[e,e]*q2(-(e+1))) for e in active)
        assert [(Q(x),Q(w)) for x,w in spectrum]==truth
        observed=set()
        for x,w in spectrum:
            x=Q(x); w=Q(w)
            exponent=x.denominator.bit_length()-1
            assert x.numerator==1 and 2**exponent==x.denominator
            e=exponent-1; observed.add(e)
            global_amplitude=w*q2(exponent*(time+1))
            assert global_amplitude==amp[e]
            if e not in recovered: recovered[e]=[time,None,global_amplitude]
        assert observed==active
        for e in set(recovered)-observed:
            if recovered[e][1] is None: recovered[e][1]=time
        checked_epochs+=1
        if event[0]=="finish":
            assert len(active)==1
            break
        before=state
        state={(i,j):p*q2(-(i+1)*duration) if i==j else p
               for (i,j),p in state.items()}
        assert sum(state.values()) <= sum(before.values()) <= 1
        time+=duration
        kind=event[0]
        if kind=="split":
            _,c,l,r,g,rho=event
            assert c in active and l not in birth and r not in birth and l!=r
            death[c]=time; birth[l]=birth[r]=time
            old_c=state[c,c]
            routes=lambda e: {l:g,r:1-g} if e==c else {e:Q(1)}
            J=pair_law(g,rho)
            assert sum(J.values())==1 and all(p>=0 for p in J.values())
            next_state=defaultdict(Q)
            for (i,j),p in state.items():
                if i==c and j==c:
                    for (u,v),prob in J.items():
                        next_state[l if u=="L" else r,l if v=="L" else r]+=p*prob
                else:
                    for u,pu in routes(i).items():
                        for v,pv in routes(j).items():next_state[u,v]+=p*pu*pv
                checked_pairs+=1
            active.remove(c); active.update([l,r]); state=dict(next_state)
            ghat,rhat=decode_pair_ratios(sp.Rational(state[l,l]/old_c),
                                       sp.Rational(state[r,r]/old_c))
            assert (Q(ghat),Q(rhat))==(g,rho)
            hybrid_count+=1
            for e in [l,r]:amp[e]=Q(e+1)*state[e,e]*q2((e+1)*time)
        elif kind=="merge":
            _,children,p=event; children=set(children)
            assert children and children<=active and p not in birth
            for e in children:death[e]=time
            birth[p]=time
            next_state=defaultdict(Q)
            for (i,j),prob in state.items():
                next_state[p if i in children else i,p if j in children else j]+=prob
                checked_pairs+=1
            active-=children; active.add(p); state=dict(next_state)
            amp[p]=Q(p+1)*state[p,p]*q2((p+1)*time)
        else:raise AssertionError(kind)
        assert all(p>=0 for p in state.values())
        assert all(i in active and j in active for i,j in state)
        assert all(state[e,e]>0 for e in active)
        states.append((time,sorted(active),str(sum(state.values()))))
    for e in birth:
        assert recovered[e]==[birth[e],death.get(e),amp[e]]
    # Incidence is equality of recovered endpoints, with no knowledge of events.
    for t in set(death.values()):
        old=sorted(e for e,d in death.items() if d==t)
        new=sorted(e for e,b in birth.items() if b==t)
        assert old==sorted(e for e,rec in recovered.items() if rec[1]==t)
        assert new==sorted(e for e,rec in recovered.items() if rec[0]==t)
    return {"epochs":checked_epochs,"pair_transitions":checked_pairs,
            "hybrid_inverses":hybrid_count,"edges":len(birth)}


def random_network(rng,hybrids):
    active={0}; next_edge=1; events=[]
    for j in range(hybrids):
        c=rng.choice(sorted(active)); l,r=next_edge,next_edge+1; next_edge+=2
        g=rng.choice([Q(1,3),Q(2,5),Q(3,4)])
        rho=rng.choice([Q(0),Q(1,4),Q(3,5),Q(1)])
        events.append(("split",c,l,r,g,rho)); active.remove(c);active.update([l,r])
        if len(active)>2 and rng.randrange(2):
            children=rng.sample(sorted(active),2);p=next_edge;next_edge+=1
            events.append(("merge",children,p));active-=set(children);active.add(p)
    while len(active)>1:
        children=rng.sample(sorted(active),2);p=next_edge;next_edge+=1
        events.append(("merge",children,p));active-=set(children);active.add(p)
    return events


def main():
    rng=random.Random(290911)
    totals={"networks":0,"epochs":0,"pair_transitions":0,"hybrid_inverses":0,"edges":0}
    for r in range(1,5):
        for trial in range(3):
            result=run_events(random_network(rng,r));totals["networks"]+=1
            for key,value in result.items():totals[key]+=value
    # Exhaustive exact inversion on a rational interior grid and both endpoints.
    inverse_cases=0
    for den in range(2,10):
        for num in range(1,den):
            g=Q(num,den)
            for rho in [Q(0),Q(1,5),Q(1,2),Q(4,5),Q(1)]:
                J=pair_law(g,rho)
                assert sum(J.values())==1
                gh,rh=decode_pair_ratios(sp.Rational(J["L","L"]),sp.Rational(J["R","R"]))
                assert (Q(gh),Q(rh))==(g,rho)
                inverse_cases+=1
    totals["additional_pair_parameter_cases"]=inverse_cases
    totals["arithmetic"]="exact rational"
    totals["Lean_compilation"]="not performed"
    print(json.dumps(totals,indent=2))


if __name__=="__main__":main()
