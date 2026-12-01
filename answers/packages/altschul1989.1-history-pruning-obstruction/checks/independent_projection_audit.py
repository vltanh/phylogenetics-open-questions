"""Independent actual-column projection audit, first written by the root agent.
Extended to the final strictly slack feasible incumbent and n-dependent ratio.
Exact rational arithmetic; no Lean execution.
"""
from itertools import product, combinations
from fractions import Fraction
from math import factorial

def ranks(n):
    return [p for p in product(range(n), repeat=n)
            if set(p) == set(range(max(p)+1))]

def columns(p, reverse=False, suffix=False):
    order = range(max(p),-1,-1) if reverse else range(max(p)+1)
    return [tuple(('z' if suffix else str(i)) if p[i]==r else None
                  for i in range(len(p))) for r in order]

def score(cols,g,e,s):
    result=Fraction(0)
    for i,j in combinations(range(len(cols[0])),2):
        prev=0
        for col in cols:
            a,b=col[i],col[j]
            if a is None and b is None:
                continue
            state=1 if b is None else 2 if a is None else 0
            if state:
                result += e + (g if state != prev else 0)
            else:
                result += 0 if a==b else s
            prev=state
    return result

def verify(n,delta):
    g=e=Fraction(1)
    s=2*(g+e)-delta
    ps=ranks(n)
    pairs=list(combinations(range(n),2))
    costs=[]
    for p in ps:
        ties=sum(p[i]==p[j] for i,j in pairs)
        cost=score(columns(p),g,e,s)
        assert cost==2*(g+e)*len(pairs)-delta*ties
        costs.append(cost)
        assert score(columns(p)+[('z',)*n],g,e,s)==cost
    baseline = 2*(g+e)*len(pairs)
    incumbent_cols = columns(tuple(range(n))) + [
        tuple('z' if i == n-1 else None for i in range(n)),
        tuple(None if i == n-1 else 'z' for i in range(n))]
    incumbent = score(incumbent_cols,g,e,s)
    assert incumbent == baseline + (g+2*e)*(n-1)
    assert all(cost < incumbent for cost in costs)
    if delta == Fraction(1,n):
        assert incumbent/(s*len(pairs)) == 1 + Fraction(7,4*n-1)
    total=0
    exposed=0
    for pi,p in enumerate(ps):
        rp=columns(p,reverse=True,suffix=True)
        own=score(columns(p)+rp,g,e,s)
        is_exposed=True
        for qi,q in enumerate(ps):
            A=sum(p[i]!=p[j] and q[i]==q[j] for i,j in pairs)
            B=sum(p[i]==p[j] and q[i]!=q[j] for i,j in pairs)
            C=sum((p[i]-p[j])*(q[i]-q[j])<0 for i,j in pairs)
            difference=score(columns(q)+rp,g,e,s)-own
            assert difference==(g-delta)*A+delta*B+g*C
            if p!=q:
                if delta>0: assert difference>0
                if len(set(p))==n: assert difference>0
                is_exposed &= difference>0
            total+=1
        exposed+=is_exposed
    assert exposed==(len(ps) if delta>0 else factorial(n))
    return {'n':n,'delta':str(delta),'histories':len(ps),'exposed':exposed,
            'exact_comparisons':total,'baseline_bound':str(baseline),'feasible_incumbent':str(incumbent),
            'strictly_below_incumbent':len(costs),
            'optimum':str(s*len(pairs))}

if __name__=='__main__':
    for n in range(2,5):
        for delta in sorted({Fraction(0),Fraction(1,2),Fraction(1,100),Fraction(1,n)}):
            print(verify(n,delta))
