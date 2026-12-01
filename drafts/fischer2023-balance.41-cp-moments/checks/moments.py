"""Exact CP-rank moments by cumulative-moment tables at small-tree rank cuts."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb,factorial


def h(x):
    return 1+x*(x-1)//2


def cp(x,y):
    return h(max(x,y))+min(x,y)


def split_weight(n,i,model):
    return comb(n-2,i-1) if model=='Yule' else 1


def total(n,model):
    return factorial(n-1) if model=='Yule' else comb(2*n-2,n-1)//n


def small_rows(D,model):
    rows=[{}, {1:1}]
    pairs={1:None}
    for n in range(2,D+1):
        row=defaultdict(int)
        for i in range(1,n//2+1):
            j=n-i
            w=(2 if i<j else 1)*split_weight(n,i,model)
            for a,x in rows[i].items():
                for b,y in rows[j].items():
                    z=cp(a,b)
                    row[z]+=w*x*y
                    pairs[z]=(max(a,b),min(a,b))
        assert sum(row.values())==total(n,model)
        rows.append(dict(row))
    return rows,pairs


def add(*rows):
    return [sum(t) for t in zip(*rows)]


def sub(a,b):
    return [x-y for x,y in zip(a,b)]


def scalar(w,A):
    return [w*x for x in A]


@cache
def fact(k):
    return factorial(k)


def product(a,b,k):
    """Signed Kronecker substitution with a bound on every convolution digit."""
    bound=min(len(a),len(b))*max(map(abs,a),default=0)*max(map(abs,b),default=0)
    if not bound:
        return [0]*(k+1)
    if k<20:
        return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(k+1)]
    width=bound.bit_length()+2
    base=1<<width
    def pack(v):
        x=0
        for t in reversed(v):
            x=(x<<width)+t
        return x
    x=pack(a)*pack(b)
    out=[]
    for _ in range(k+1):
        c=x%base
        if c>=base//2:
            c-=base
        out.append(c)
        x=(x-c)>>width
    return out


def plus_moments(a,b,k):
    if not a[0] and all(x==0 for x in a[:k+1]):
        return [0]*(k+1)
    if not b[0] and all(x==0 for x in b[:k+1]):
        return [0]*(k+1)
    f=fact(k)
    prod=product([a[i]*(f//fact(i)) for i in range(k+1)],
                 [b[i]*(f//fact(i)) for i in range(k+1)],k)
    return [x*fact(i)//(f*f) for i,x in enumerate(prod)]


def powers(a,k):
    return [a**j for j in range(k+1)]


def h_moments(a,k):
    if a[0]==0:
        return [0]*(k+1)
    centered=plus_moments([x*(1<<j) for j,x in enumerate(a[:2*k+1])],powers(-1,2*k),2*k)
    square=[centered[2*j] for j in range(k+1)]
    shifted=plus_moments(square,powers(7,k),k)
    return [x>>(3*j) for j,x in enumerate(shifted)]


def collect(N,model):
    D=max(1,N//2)
    rows,pairs=small_rows(D,model)
    if N==1:
        return (Q(1),Q(0))
    cuts=sorted(pairs)
    at={x:i for i,x in enumerate(cuts)}
    destinations=defaultdict(list)
    for t,ab in pairs.items():
        if ab:
            a,b=ab
            destinations[a].append((at[t],at[b]))
    K=2**(N-D+1)
    laws={}
    for size in range(1,D+1):
        before=[0]*(K+1)
        cumulative=[]
        for x in cuts:
            if x in rows[size]:
                before=add(before,scalar(rows[size][x],powers(x,K)))
            cumulative.append(before)
        laws[size]=(cumulative,before)
    for n in range(D+1,N+1):
        k=2**(N-n+1)
        zero=[0]*(k+1)
        blank=[0]*(2*k+1)
        out=[zero[:] for _ in cuts]
        all_m=zero[:]
        for i in range(1,n//2+1):
            j=n-i
            P,Pall=laws[i]
            S,Sall=laws[j]
            w=(2 if i<j else 1)*split_weight(n,i,model)
            pc=sc=blank
            accum=zero[:]
            for c,x in enumerate(cuts):
                px=rows[i].get(x,0) if i<=D else 0
                sx=rows[j].get(x,0) if j<=D else 0
                # Both daughters cannot lie in the same open cut interval.
                po=sub(sub(P[c][:2*k+1],pc),scalar(px,powers(x,2*k))) if i>D else blank
                so=sub(sub(S[c][:2*k+1],sc),scalar(sx,powers(x,2*k))) if j>D else blank
                if po[0]:
                    accum=add(accum,plus_moments(h_moments(po,k),sc,k))
                if so[0]:
                    accum=add(accum,plus_moments(h_moments(so,k),pc,k))
                def boundary(b):
                    limit=add(scalar(px,S[b][:k+1]),scalar(sx,P[b][:k+1]))
                    base=plus_moments(powers(h(x),k),limit,k)
                    if b==c and px*sx:
                        base=sub(base,scalar(px*sx,powers(h(x)+x,k)))
                    return base
                for t,b in destinations[x]:
                    out[t]=add(out[t],scalar(w,add(accum,boundary(b))))
                if px or sx:
                    accum=add(accum,boundary(c))
                pc,sc=P[c][:2*k+1],S[c][:2*k+1]
            po,so=sub(Pall[:2*k+1],pc),sub(Sall[:2*k+1],sc)
            if po[0]:
                accum=add(accum,plus_moments(h_moments(po,k),sc,k))
            if so[0]:
                accum=add(accum,plus_moments(h_moments(so,k),pc,k))
            all_m=add(all_m,scalar(w,accum))
        assert all_m[0]==total(n,model)
        laws[n]=(out,all_m)
    mass,a,b=laws[N][1]
    mean=Q(a,mass)
    return mean,Q(b,mass)-mean*mean


def check():
    for model in ['PDA','Yule']:
        rows,_=small_rows(13,model)
        for n in range(1,14):
            d=rows[n]
            m=sum(d.values())
            a=Q(sum(i*p for i,p in d.items()),m)
            b=Q(sum(i*i*p for i,p in d.items()),m)
            assert collect(n,model)==(a,b-a*a)
            if n>=5:
                ranked=sorted(d,reverse=True)
                seed=6
                for _ in range(n-5):
                    seed=h(seed)+1
                assert ranked[2]==seed
                assert Q(d[ranked[1]],d[ranked[0]])==(Q(1,2) if model=='Yule' else Q(1,4))
        print(model,'all raw moments against full exact distribution for 1..13; third ranks and probabilities')
    # This finite difference identity independently exercises high orders and signed binomial shifts.
    a=[sum(w*x**j for x,w in [(1,5),(7,2),(13,4)]) for j in range(81)]
    assert h_moments(a,40)==[sum(w*h(x)**j for x,w in [(1,5),(7,2),(13,4)]) for j in range(41)]


if __name__=='__main__':
    check()
