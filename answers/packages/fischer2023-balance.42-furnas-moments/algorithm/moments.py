"""Exact Furnas-rank moments. Only the first half of the sizes need probability tables."""
from fractions import Fraction as Q
from math import comb,factorial


def wedderburn(N):
    W=[0,1]
    for n in range(2,N+1):
        h=n//2
        W.append(sum(W[i]*W[n-i] for i in range(1,(n+1)//2))+
                 (W[h]*(W[h]+1)//2 if n%2==0 else 0))
    return W


def total(n,model):
    return factorial(n-1) if model=='Yule' else comb(2*n-2,n-1)//n


def factor(n,i,model):
    return comb(n-2,i-1) if model=='Yule' else 1


def weights(N,model,W):
    rows=[[],[1]]
    for n in range(2,N+1):
        row=[]
        for i in range(1,n//2+1):
            j=n-i
            split=factor(n,i,model)
            if i<j:
                row.extend(2*split*a*b for a in rows[i] for b in rows[j])
            else:
                for k,a in enumerate(rows[i]):
                    row.append(split*a*a)
                    row.extend(2*split*a*b for b in rows[i][k+1:])
        assert len(row)==W[n] and sum(row)==total(n,model)
        rows.append(row)
    return rows


def moments(N,model):
    if model not in ("Yule", "PDA"):
        raise ValueError("model must be Yule or PDA")
    if type(N) is not int or N < 0:
        raise ValueError("N must be a nonnegative integer")
    W=wedderburn(N)
    mass=weights(max(1,N//2),model,W)
    first,second=[0,1],[0,1]
    for n in range(2,N+1):
        off=a=b=0
        for i in range(1,n//2+1):
            j=n-i
            if i<j:
                t=off-W[j]
                x=W[j]*first[i]+first[j]
                m=t+x
                s=t*t+2*t*x+W[j]**2*second[i]+second[j]+2*W[j]*first[i]*first[j]
                block=W[i]*W[j]
                count=2*factor(n,i,model)*total(i,model)*total(j,model)
            else:
                row=mass[i]
                s0=s1=s2=0
                m=s=0
                for k in range(W[i],0,-1):
                    p=row[k-1]
                    h=off+(k-1)*W[i]-k*(k-1)//2
                    m+=p*p*(h+k)+2*p*(h*s0+s1)
                    s+=p*p*(h+k)**2+2*p*(h*h*s0+2*h*s1+s2)
                    s0+=p
                    s1+=k*p
                    s2+=k*k*p
                m=Q(m,s0*s0)
                s=Q(s,s0*s0)
                block=W[i]*(W[i]+1)//2
                count=factor(n,i,model)*total(i,model)**2
            a+=count*m
            b+=count*s
            off+=block
        assert off==W[n]
        first.append(Q(a,total(n,model)))
        second.append(Q(b,total(n,model)))
    return {n:(first[n],second[n]-first[n]**2) for n in range(1,N+1)}
