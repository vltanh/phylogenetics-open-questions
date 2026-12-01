from fractions import Fraction as F
from itertools import product
from random import Random
from windows import best_column,decode,dot,encode,exact_key,options,row_vectors,score,solve,walsh


def main():
    rng=Random(927)
    q={'0':F(1,2),'1':F(1,2)}
    cases=0
    for size in range(1,9):
        P=1<<(size-1).bit_length()
        for sign in product((-1,1),repeat=P-1):
            coeff=[F(1+sum(walsh(i,j)*sign[j-1] for j in range(1,P)),P) for i in range(P)]
            assert sum(coeff)==1 and sum(x*x for x in coeff)==1
            assert sum(abs(x) for x in coeff)**2<=P
            cases+=1
    passed=0
    for n,length,extra in [(3,3,1),(3,3,2),(4,3,3),(4,4,2),(3,4,4)]:
        strings=[''.join(rng.choice('01') for _ in range(length+extra)) for _ in range(n)]
        rows=options(strings,length); v=row_vectors(rows,q); wt=(2,)*(2*length)
        cols=encode(v); P=max(1<<(len(r)-1).bit_length() for r in rows)
        for _ in range(50):
            signs=[1]+[rng.choice((-1,1)) for _ in cols[1:]]
            z=tuple(sum(s*c[k] for c,s in zip(cols,signs)) for k in range(len(wt)))
            selected=decode(rows,v,z,wt)
            values=[row[opts.index(x)] for opts,row,x in zip(rows,v,selected)]
            S=tuple(map(sum,zip(*values)))
            loss=(1 if P<=2 else P)
            assert loss*dot(S,S,wt)>=dot(z,z,wt)
        opt=max(product(*rows),key=lambda a:exact_key(a,q))
        candidate=best_column(rows,q)
        assert score(candidate,q)+1e-10>=score(opt,q)/length
        answer=solve(strings,length,q,seed=passed)
        assert all(x in row for row,x in zip(rows,answer))
        assert exact_key(answer,q)>=exact_key(candidate,q)
        passed+=1
    print(cases,'Walsh coefficient vectors; 250 rounded-direction checks;',passed,'SDP and exhaustive IC comparisons.')


if __name__=='__main__':
    main()
