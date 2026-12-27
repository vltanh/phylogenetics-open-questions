"""Compare rank polynomials to a Markov chain on labelled active and frozen families."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from family_counts import rate,marked_law,distribution

def advance(distrib,n,theta):
    high=rate(n,theta);out=defaultdict(F)
    for (blocks,old),p in distrib.items():
        b=len(blocks)
        if b==1:
            out[blocks,old]+=p;continue
        out[blocks,old]+=p*(1-rate(b,theta)/high)
        for a in blocks:
            out[tuple(i for i in blocks if i!=a),tuple(sorted(old+(a,)))]+=p*theta/(2*high)
        for a,c in combinations(blocks,2):
            rem=tuple(i for i in blocks if i!=a and i!=c)
            out[tuple(sorted(rem+(a|c,))),old]+=p/high
    return out

def run():
    checks=0
    for n in range(2,6):
        for theta in [F(0),F(1,3),F(1),F(3)]:
            dist={(tuple(1<<i for i in range(n)),()):F(1)}
            for step in range(8):
                active=[F(0)]*(n+1);count=list(active);ibd=F(0)
                for (b,f),p in dist.items():
                    active[len(b)]+=p;count[len(b)+len(f)]+=p
                    if len(b)+len(f)==1:ibd+=p
                assert marked_law(n,theta,active)==count and sum(count)==1
                bare=F(1)
                for j in range(2,n+1):bare*=F(j-1)/(theta+j-1)
                assert ibd==active[1]*bare
                stationary=marked_law(n,theta,[F(0),F(1)]+[F(0)]*(n-1))
                actual=sum(abs(sum(count[:k])-sum(stationary[:k])) for k in range(1,n+1))
                w=sum(active[b]*sum(F(j-1)/(j-1+theta) for j in range(2,b+1)) for b in range(1,n+1))
                assert w==actual
                checks+=1;dist=advance(dist,n,theta)
    for n in range(1,7):
        for t in (F(0),F(1,10),F(1)):
            p,e,_=distribution(n,1,t,F(1,10**5));q,f,_=distribution(n,1,t,F(1,10**8))
            assert sum(p)==1 and sum(q)==1 and min(p)>=0 and e<=F(1,10**5)
            assert sum(abs(i-j) for i,j in zip(p,q))/2<=e+f
    print(checks,'labelled-chain comparisons of counts, identity probabilities and Wasserstein distances; 18 certification refinements passed.')
if __name__=='__main__':run()
