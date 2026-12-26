from fractions import Fraction as F
from itertools import product
from random import Random
from windows import best_column,decode,dot,encode,exact_key,options,row_vectors,score,solve,walsh


def main():
    rng=Random(927)
    q={'0':F(1,2),'1':F(1,2)}
    for size in range(1,9):
        P=1<<(size-1).bit_length()
        for sign in product((-1,1),repeat=P-1):
            coeff=[F(1+sum(walsh(i,j)*sign[j-1] for j in range(1,P)),P) for i in range(P)]
            assert sum(coeff)==1 and sum(x*x for x in coeff)==1
            assert sum(abs(x) for x in coeff)**2<=P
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
        answer=solve(strings,length,q,seed=n+extra)
        assert all(x in row for row,x in zip(rows,answer))
        assert exact_key(answer,q)>=exact_key(candidate,q)
    large={str(a):F(1,9) for a in range(9)}
    answer=solve(['038','543','780'],2,large)
    assert all(w in row for w,row in zip(answer,options(['038','543','780'],2)))
    for starts in product('012', repeat=3):
        strings=[x+'012' for x in starts]
        prob={'0':F(1,2),'1':F(1,3),'2':F(1,6)}
        rows=options(strings,2)
        optimum=max(score(w,prob) for w in product(*rows))
        assert score(best_column(rows,prob),prob)+1e-10>=optimum/2
    overlap_checks(q)
    print('Walsh, decoding, SDP, column and shifted binary window checks passed.')


def sign(p,t):
    return (-1)**(t%p%2)


def overlap_checks(q):
    from math import log
    for p,r in [(2,3),(3,5),(5,7),(7,11)]:
        for a,b in product(range(p),range(r)):
            v=0
            for t in range(3*p*r):
                v+=sign(p,a+t)*sign(r,b+t)
                if (t+1)%(p*r)==0:
                    assert abs(v)<=(t+1)//(p*r)
                assert abs(v)*p*r<=t+1+(p*r)**2

    # The right vertices have projections (a,a) and (a,1-a) from the rows.
    # Filler periods are private. Short tiles exercise all boundary offsets.
    tiles=[[3,7,13,17,5,11,19,23],[3,11,29,31,5,7,37,41]]
    T=17
    width=2*T
    signs=[[sign(p,i) for p in row for i in range(T)] for row in tiles]
    bits=[''.join('0' if z==1 else '1' for z in row) for row in signs]
    def label(s):
        seen={t//(2*width) for t in range(s,s+width) if t%(2*width)<width}
        assert len(seen)<=1
        return next(iter(seen),0)
    for s,t in product(range(3*width+1),repeat=2):
        a,b=label(s),label(t)
        offsets={}
        power=0
        for j in range(width):
            x,y=signs[0][s+j],signs[1][t+j]
            power+=(x+y)**2
            pair=((s+j)//T,(t+j)//T)
            offsets[pair]=offsets.get(pair,0)+x*y
        common=0
        for (i,h),val in offsets.items():
            p,r=tiles[0][i],tiles[1][h]
            if p==r:
                assert (i//4,h//4)==(a,b) and i%4==h%4<2
                common+=1
                assert val<=T
            else:
                assert abs(val)*p*r<=T+(p*r)**2
        assert common<=1
        if s%(2*width)==t%(2*width)==0:
            assert common==1
        w=[bits[0][s:s+width],bits[1][t:t+width]]
        weighted=2*4*width*log(2)*score(w,q)
        assert power<=weighted+1e-10 and weighted<=2*log(2)*power+1e-10


if __name__=='__main__':
    main()
