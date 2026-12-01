"""Independent exhaustive ordered-shape enumeration, with sequential Yule rankings."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import comb, factorial
from moments import moment_table


@cache
def shapes(n):
    if n == 1:
        return [None]
    return [(left, right) for k in range(1,n) for left in shapes(k)
            for right in shapes(n-k)]


@cache
def analyze(t):
    if t is None:
        return 0, 0, 0
    a, x, _ = analyze(t[0])
    b, y, _ = analyze(t[1])
    h = max(a, b) + 1
    return h, x+y+Fraction(1,h), x+y


@cache
def grow(t):
    if t is None:
        return [(None, None)]
    a, b = t
    return [(x, b) for x in grow(a)] + [(a, y) for y in grow(b)]


def run():
    limits = 10
    tables = {m: moment_table(limits,m) for m in ["yule","pda"]}
    yule = {None:1}
    for n in range(1,limits+1):
        pda = {t:1 for t in shapes(n)}
        assert sum(yule.values()) == factorial(n-1)
        assert len(pda) == comb(2*n-2,n-1)//n
        for m, weights in [("yule",yule),("pda",pda)]:
            z = sum(weights.values())
            mean = sum(v*analyze(t)[2] for t,v in weights.items())/Fraction(z)
            second = sum(v*analyze(t)[2]**2 for t,v in weights.items())/Fraction(z)
            toll = sum(v*(analyze(t)[1]-analyze(t)[2]) for t,v in weights.items())/Fraction(z)
            assert tables[m][n] == (mean,second-mean**2,toll)
            if n>1:
                def cat(j): return comb(2*j,j)//(j+1)
                by_clades = sum((Fraction(2*n,k*(k+1)) if m=="yule" else
                             Fraction((n-k+1)*cat(n-k)*cat(k-1),cat(n-1)))
                          *tables[m][k].root_toll for k in range(2,n))
                assert by_clades == mean
        if n<limits:
            new = defaultdict(int)
            for t, v in yule.items():
                for s in grow(t): new[s]+=v
            yule = new
    cherry = (None,None)
    three = (None,cherry)
    a,b = (cherry,(cherry,cherry)),(three,three)
    assert analyze(a)[:2] == (3,Fraction(23,6))
    assert analyze(b)[:2] == (3,Fraction(10,3))
    for m, low, high in [("yule",5318,5385),("pda",4040,4307)]:
        K = 50
        rows = moment_table(K,m)
        def pi(k):
            return (Fraction(2,k*(k+1)) if m=="yule" else
                    Fraction(comb(2*k-2,k-1),k*4**(k-1)))
        partial = sum(pi(k)*rows[k].root_toll for k in range(2,K+1))
        tail = (1-sum(pi(k) for k in range(2,K+1)))/K.bit_length()
        assert Fraction(low,10000) < partial <= partial + tail < Fraction(high,10000)
        marked = Fraction(1,140) if m=="yule" else Fraction(1,336)
        assert pi(6)*marked == (Fraction(1,2940) if m=="yule" else Fraction(1,8192))
    for m in tables: print(m, tables[m][6])
    print("Both models agree with every ordered tree and Yule growth through 10 leaves.")


if __name__ == "__main__":
    run()
