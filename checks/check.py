from collections import Counter
from fractions import Fraction
from math import comb
from random import Random

from moments import product, split_sum, totals


def naive(a,b,p):
    return [sum(a[i]*b[k-i]*abs(k-2*i)**p for i in range(k+1)) for k in range(len(a))]


def score_laws(n):
    """Exact multiplicity of each Colless score by direct Catalan root splits."""
    laws = [Counter({0:1})]
    for k in range(1,n+1):
        next_law = Counter()
        for i in range(k):
            j = k-1-i
            for s, ns in laws[i].items():
                for t, nt in laws[j].items():
                    next_law[s+t+abs(i-j)] += ns*nt
        laws.append(next_law)
    return laws


def verify():
    rng = Random(20261201)
    products = 0
    for n in (1,2,3,5,8,11,17,32,47):
        a = [rng.randrange(10**15) for _ in range(n)]
        b = [rng.randrange(10**16) for _ in range(n)]
        for p in range(8):
            assert split_sum(a,b,p) == naive(a,b,p)
            products += 1
    assert product([0,0], [1,2]) == [0]*3
    print(products, 'full triangular-product vectors agree with direct sums')
    row = totals(127,5)
    laws = score_laws(19)
    for k, law in enumerate(laws):
        for r in range(6):
            assert row[r][k] == sum(c**r * m for c,m in law.items())
    print('120 totals through order five agree with full score distributions')
    # Independent nonnegative conditional variance and earlier catalogue sum for the mean.
    for n in range(1,128):
        weights = row[0]
        catalan = weights[n]
        mean = Fraction(row[1][n], catalan)
        variance = Fraction(row[2][n], catalan)-mean**2
        expected_var = 0
        for a in range(n):
            b = n-1-a
            left = Fraction(row[1][a], weights[a])
            right = Fraction(row[1][b], weights[b])
            left_var = Fraction(row[2][a],weights[a])-left**2
            right_var = Fraction(row[2][b],weights[b])-right**2
            expected_var += Fraction(weights[a]*weights[b],catalan)*(left_var+right_var+(left+right+abs(a-b)-mean)**2)
        assert variance == expected_var
        central = lambda i: comb(2*i,i)
        old = 4**n-sum(central(n-j)*central(j//2)*central((j+1)//2) for j in range(n+1))
        assert row[1][n] == old
    mean = Fraction(row[1][9], row[0][9])
    assert mean == Fraction(50828,2431)
    assert Fraction(row[2][9],row[0][9])-mean**2 == Fraction(336597582,5909761)
    print('127 means and 127 variances agree with independent moment identities; 10-leaf example reproduced')


if __name__ == '__main__':
    verify()
