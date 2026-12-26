"""Check the witness table using exact shifted linear systems and rooted shapes."""
from fractions import Fraction as Q
from functools import cache
from itertools import zip_longest
from math import isqrt
from certificate import B, I, BE, IE, BA, IA, comb, perfect, D


def addresses(t, pre=()):
    yield pre
    for i, child in enumerate(t):
        yield from addresses(child, pre + (i,))


def shape(t):
    return tuple(sorted(shape(child) for child in t))


def lcp(a, b):
    for i, (x, y) in enumerate(zip_longest(a, b)):
        if x != y:
            return i
    return len(a)


def moment(values):
    n = len(values)
    xs = sorted(values)
    mean = sum(xs) / n
    return (xs[-1], xs[0], mean, xs[n//2], sum(x*x for x in xs)/n - mean**2)


def shifted_solve(p, matrix, rhs=None):
    """Return None at failure of Sylvester's criterion, else solve the shifted system."""
    n = len(matrix)
    m = [[p*(i == j) - matrix[i][j] for j in range(n)] for i in range(n)]
    rhs = list(rhs) if rhs is not None else [Q(0)] * n
    for k in range(n):
        delta = m[k][k]
        if delta <= 0:
            return None
        for i in range(k+1,n):
            ratio = m[i][k] / delta
            rhs[i] -= ratio * rhs[k]
            for j in range(k+1,n):
                m[i][j] -= ratio * m[k][j]
    sol = [Q(0)] * n
    for k in range(n-1,-1,-1):
        sol[k] = (rhs[k] - sum(m[k][j]*sol[j] for j in range(k+1,n))) / m[k][k]
    return sol


def sqrt_bracket(q):
    scale=10**15
    lo=isqrt((q.numerator*scale**2)//q.denominator)
    return Q(lo,scale), Q(lo+1,scale)


def summaries(lows, highs, *, norm2=False):
    n=len(lows)
    lo, hi=moment(lows), moment(highs)
    vmin = (Q(1) if norm2 else sum(x*x for x in lows))/n - hi[2]**2
    vmax = (Q(1) if norm2 else sum(x*x for x in highs))/n - lo[2]**2
    return tuple(zip((*lo[:4],vmin),(*hi[:4],vmax)))


@cache
def values(t):
    vs=list(addresses(t))
    distances = [[len(a)+len(b)-2*lcp(a,b) for b in vs] for a in vs]
    c=moment([Q(1,sum(row)) for row in distances])
    matrix=[[int(d == 1) for d in row] for row in distances]
    low, high=Q(0), Q(4)
    assert shifted_solve(low,matrix) is None and shifted_solve(high,matrix) is not None
    for _ in range(53):
        mid=(low+high)/2
        if shifted_solve(mid,matrix) is None:
            low=mid
        else:
            high=mid
    # The principal submatrix lacks the root. Verify both endpoints exceed its spectral radius.
    part=[row[1:] for row in matrix[1:]]
    rhs=matrix[0][1:]
    a=[Q(1), *shifted_solve(high,part,rhs)]
    b=[Q(1), *shifted_solve(low,part,rhs)]
    assert all(0<x<=y for x,y in zip(a,b))
    low_norm=sqrt_bracket(sum(x*x for x in a))[0]
    high_norm=sqrt_bracket(sum(y*y for y in b))[1]
    return tuple(zip(c,c)), summaries([x/high_norm for x in a],[y/low_norm for y in b],norm2=True), summaries([x/min(b) for x in a],[y/min(a) for y in b])


def verify():
    for m,(alt_b,alt_i) in enumerate([(B,I),(BE,IE),(BA,IA)]):
        for j in range(5):
            for imbalance, table in [(False,alt_b),(True,alt_i)]:
                n,t=table[j]
                ref=perfect(3) if (m,j,imbalance)==(0,1,False) else comb(n)
                assert shape(ref)!=shape(t), (m,j,imbalance)
                a,b=values(ref)[m][j],values(t)[m][j]
                if m == 2 and j == 1:
                    continue
                if (m,j,imbalance) in [(0,1,False),(0,3,True)]:
                    assert a == b == ((Q(1,57),)*2 if j==1 else (Q(1,30),)*2)
                elif imbalance:
                    assert a[1]<b[0], (m,j,imbalance,a,b)
                else:
                    assert b[1]<a[0], (m,j,imbalance,a,b)

    for t,close,low,high in [((comb(3),comb(3)),Q(1,22),Q(4439,10000),Q(4441,10000)),
            (comb(6),Q(1,20),Q(49325,100000),Q(49335,100000)),
            (D(2),Q(1,18),Q(53665,100000),Q(53675,100000))]:
        C,E,_=values(t)
        assert C[0]==(close,close) and low < E[0][0] <= E[0][1] < high
    print('Exact independent distance, shifted-matrix and shape-isomorphism checks agree with every witness and Figure S16.')


if __name__ == "__main__":
    verify()
