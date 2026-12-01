"""Check against all ordered shapes and exact split laws, then test clade sums."""
from collections import Counter
from functools import cache
from fractions import Fraction as Q
from math import comb, factorial
from moments import cat, expected_clades, kernel, moments, simultaneous, split


@cache
def shapes(n):
    if n == 1:
        return [((),1)]
    return [((a,b),u*v*comb(n-2,i-1)) for i in range(1,n)
            for a,u in shapes(i) for b,v in shapes(n-i)]


def evaluate(tree, toll):
    if not tree:
        return 1,0
    i,u = evaluate(tree[0],toll)
    j,v = evaluate(tree[1],toll)
    return i+j,u+v+(0 if i==j else toll(min(i,j),max(i,j)))


def verify():
    for model in ("Yule","PDA"):
        for toll in (lambda i,j: j-i, lambda i,j:(j-i)**2, lambda i,j: Q(2*i+j,j+1)):
            calls = Counter()
            def oracle(i,j):
                assert i<j
                calls[i,j] += 1
                return toll(i,j)
            N=50
            mean,var,b,u=moments(model,N,oracle)
            assert len(calls)==(N-1)**2//4 and max(calls.values())==1
            for n in range(1,N+1):
                assert kernel(model,n,b)==mean[n] and kernel(model,n,u)==var[n]
                if n>=4:
                    p=split(model,4,2)
                    assert var[n]>=expected_clades(model,n,4)*p*(1-p)*(toll(1,2)+toll(1,3))**2
                if n<=10:
                    pairs=[(evaluate(t,toll)[1],w if model=="Yule" else 1) for t,w in shapes(n)]
                    z=sum(w for _,w in pairs)
                    assert z==(factorial(n-1) if model=="Yule" else cat(n-1))
                    assert sum(x*w for x,w in pairs)/Q(z)==mean[n]
                    assert sum((x-mean[n])**2*w for x,w in pairs)/z==var[n]
        print(model,"three tolls, all plane shapes through 10, clade sums through 50, exactly",len(calls),"queries")
    for model in ("Yule","PDA"):
        for n in range(3,15):
            base=moments(model,n,lambda i,j:1)[0][n]
            for i in range(1,n//2+1):
                for j in range(i+1,n-i+1):
                    result=moments(model,n,lambda a,b: 1+((a,b)==(i,j)))[0][n]
                    assert result>base
    calls=[]
    both=simultaneous(("Yule","PDA"),50,lambda i,j: calls.append((i,j)) or (j-i))
    assert len(calls)==len(set(calls))==600
    for model in both:
        assert both[model]==moments(model,50,lambda i,j:j-i)
    print("Both models together: 600 queries at N=50.")
    print("All single-coordinate perturbations distinguished through n=14.")


if __name__=="__main__":
    verify()
