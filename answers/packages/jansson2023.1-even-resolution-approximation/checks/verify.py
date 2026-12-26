#!/usr/bin/env python3
"""Checks literal tree semantics separately from the template predicate."""
from fractions import Fraction as F
from itertools import combinations,permutations,product
import json,random
from solver import Quad,Template,solve

def clusters(t):
    if isinstance(t,str):return frozenset([t]),[]
    outputs=[clusters(c) for c in t]
    leaves=frozenset().union(*(x for x,_ in outputs))
    return leaves,[leaves]+[x for _,rows in outputs for x in rows]

def displayed(t,a,b,c):
    return any(a in C and b in C and c not in C for C in clusters(t)[1])

def main():
    rng=random.Random(20261129); reports={}
    mass_checks=0
    for q in range(2,41):
        t=Template(q)
        assert sum(t.p,Quad())==Quad(1)
        assert all(p.sign()>0 for p in t.p)
        if q%2:
            k=(q+1)//2;expected=Quad(F(k*k-1,3*k*k))
        else:
            k=q//2;D=(k-1)*Quad(0,1)+3
            expected=(1-5/D**2)/3
            if q>=4:assert Quad(F(k*k-1,3*k*k))<expected
        assert expected==t.ratio
        mass_checks+=1
    reports['exact_template_moments']=mass_checks
    # Every assignment into the small templates, including empty and unary groups.
    tested=0
    for n,q in [(3,2),(4,2),(4,3),(5,4),(6,5)]:
        t=Template(q);taxa=list(map(str,range(n)))
        for values in product(range(t.s),repeat=n):
            assignment=dict(zip(taxa,values));tree=t.literal_tree(assignment)
            leaves,Cs=clusters(tree)
            assert leaves==frozenset(taxa) and len(Cs)==q
            for a,b,c in permutations(taxa,3):
                if t.supports(assignment[a],assignment[b],assignment[c]):
                    assert displayed(tree,a,b,c)
            tested+=1
    reports['literal_assignment_normalization_and_padding']=tested
    random_cases=0
    for n in range(3,13):
        for q in range(2,n):
            taxa=list(map(str,range(n)))
            for _ in range(8):
                rows=[]
                for _ in range(min(2*n,30)):
                    a,b,c=rng.sample(taxa,3)
                    rows.append((a,b,c,F(rng.randrange(20),rng.randrange(1,30))))
                tree,score,t,assignment,trace=solve(taxa,rows,q)
                literal=sum((w for a,b,c,w in rows if displayed(tree,a,b,c)),F())
                assert literal>=score
                assert t.ratio*sum((w for *_,w in rows),F())<=score
                assert all(x<=y for x,y in zip(trace,trace[1:]))
                random_cases+=1
    reports['weighted_solver_cases']=random_cases
    # Exact signs cannot be based on floating-point cancellation.
    for _ in range(1000):
        x=Quad(F(rng.randrange(-100,100),rng.randrange(1,100)),
               F(rng.randrange(-100,100),rng.randrange(1,100)))
        assert (x*x).sign()>=0
        if x.sign():assert x*x.inv()==Quad(1)
    reports['quadratic_field_checks']=1000
    print(json.dumps(reports,indent=2))
if __name__=='__main__':main()
