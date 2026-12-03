"""Counts of rooted binary galled tree-child networks with labelled leaves."""
from math import factorial


def counts(bound):
    """Return GTC[n][k] for n=1,...,bound and k=0,...,n-1."""
    # Store exponential-normalized coefficients: i! j! [z^i v^j].
    from math import comb
    binom=[[comb(n,j) for j in range(n+1)] for n in range(bound+1)]
    weights={(a,b): factorial(2*(a+b)-2)//(2**(a+b-1)*factorial(a-1))
             for a in range(1,bound+1) for b in range(bound)}
    powers={(0,0):1}
    out=[[]]+[[0]*n for n in range(1,bound+1)]
    for exponent in range(1,bound+1):
        nxt={}
        for (i,j),value in powers.items():
            for a in range(1,bound-i+1):
                for b in range(bound-j):
                    degree=(i+a,j+b)
                    nxt[degree]=nxt.get(degree,0)+value*weights[a,b]*binom[i+a][a]*binom[j+b][b]
        powers=nxt
        k=exponent-1
        for n in range(exponent,bound+1):
            divisor=factorial(exponent)
            val=powers.get((n,k),0)
            assert val%divisor==0
            out[n][k]=val//divisor
    return out
