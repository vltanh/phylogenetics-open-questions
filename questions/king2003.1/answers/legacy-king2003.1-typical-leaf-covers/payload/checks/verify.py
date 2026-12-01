"""Exact exhaustive reference checks for king2003.1."""
from cover_dp import *
from fractions import Fraction
import random,math,json
def random_tree(n,rng):
    A={i:{} for i in range(n)}
    A[n]={i:Fraction(1) for i in (0,1,2)}
    for i in (0,1,2):A[i][n]=Fraction(1)
    for x in range(3,n):
        ed=[(u,v) for u in A for v in A[u] if u<v]
        u,v=rng.choice(ed)
        w=A[u].pop(v);del A[v][u]
        t=n+x-2
        A[t]={u:w/2,v:w/2,x:Fraction(1)}
        A[u][t]=A[v][t]=w/2
        A[x][t]=Fraction(1)
    return A

def main():
    rng=random.Random(87312)
    weighted=partial=ways=0
    for n in range(4,11):
        for rep in range(80 if n<9 else 10):
            T=random_tree(n,rng)
            X=list(range(n))
            for a in T:
                for b in T[a]:
                    if a<b:
                        w=Fraction(rng.randint(1,5),2)
                        T[a][b]=T[b][a]=w
            price={x:rng.randint(1,3) for x in X}
            dd=distances(T)
            for radius in [Fraction(j,2) for j in range(13)]:
                opt,count,S,_=cover_dp(T,X,radius,price)
                want=brute(T,X,radius,price)
                assert (opt,count)==want,(n,rep,radius,opt,count,want)
                assert all(any(dd[x][z]<=radius for z in S) for x in X)
                weighted+=1
    for n in range(4,11):
        for rep in range(40):
            T=random_tree(n,rng)
            for a in T:
                for b in T[a]:T[a][b]=Fraction(1)
            X=list(range(n))
            c=cherries(T,X)
            for m in range(n+1):
                got=brute(T,X,Fraction(2),target=m)
                want=(cherry_budget(n,c,m),cherry_count_optimal(n,c,m))
                assert got==want,(n,c,m,got,want)
                partial+=1
                ways+=got[1]
    F=yule_rooted_cherry_pgf(30)
    for n in range(4,31):
        G=yule_unrooted_cherry_pgf(n,F)
        assert sum(G)==1 and all(p>=0 for p in G)
        assert sum(i*p for i,p in enumerate(G))== (
            Fraction(n,3)+Fraction(4,(n-1)*(n-2)))
    for n in range(4,21):
        P=[pda_unrooted_cherry_pmf(n,c) for c in range(n//2+1)]
        assert sum(P)==1
        mean=sum(c*p for c,p in enumerate(P))
        var=sum((c-mean)**2*p for c,p in enumerate(P))
        assert mean==Fraction(n*(n-1),2*(2*n-5))
        assert var==Fraction(n*(n-1)*(n-4)*(n-5),
                             2*(2*n-5)**2*(2*n-7))
    print(json.dumps(dict(weighted_dp_vs_brute=weighted,
        partial_cover_count_vs_brute=partial,
        counted_optimal_cover_witnesses=ways,
        yule_pgf_range=[4,30],pda_pmf_range=[4,20]),sort_keys=True))
if __name__=='__main__':
    main()
