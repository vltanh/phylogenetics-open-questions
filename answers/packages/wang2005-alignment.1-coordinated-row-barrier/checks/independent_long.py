from functools import lru_cache
from fractions import Fraction
from itertools import product
import json

def optimize(p,q,L,x,y,G,d):
    n=p+q
    fixed = ([(p-x,0)]*L if p>x else []) + ([(0,q-y)]*L if q>y else [])
    types = [0]*x+[1]*y
    steps = tuple(bits for bits in product([0,1],repeat=1+x+y) if any(bits))
    @lru_cache(None)
    def dp(state):
        if state == (len(fixed),)+(L,)*(x+y): return 0
        best=None
        for bits in steps:
            if state[0]+bits[0]>len(fixed): continue
            if any(pos+inc>L for pos,inc in zip(state[1:],bits[1:])): continue
            a,b = fixed[state[0]] if bits[0] else (0,0)
            for t,inc in zip(types,bits[1:]):
                if t==0:a+=inc
                else:b+=inc
            val=d*a*b+G*(a+b)*(n-a-b)+dp(tuple(i+j for i,j in zip(state,bits)))
            if best is None or val<best:best=val
        assert best is not None
        return best
    return dp((0,)*(1+x+y)),dp.cache_info().currsize

checks=states=0
for p in range(1,5):
    for q in range(p,6):
        for L in [1,2,3,5]:
            for G,d in [(0,0),(0,-1),(1,Fraction(-1,3)),(1,1),(1,2),(2,1),(Fraction(3,2),Fraction(1,3))]:
                for k in range(min(p,3)+1):
                    observed=None
                    for x in range(k+1):
                        for y in range(k-x+1):
                            val,st=optimize(p,q,L,x,y,G,d)
                            states+=st
                            if observed is None or val<observed:observed=val
                    D=2*G*p-(2*G-d)*q
                    predicted=2*G*L*p*q+L*min(0,k*(D-2*G*k))
                    assert observed==predicted,(p,q,L,k,G,d,observed,predicted)
                    checks+=1
print(json.dumps(dict(budget_optima=checks,dp_states=states),sort_keys=True))
