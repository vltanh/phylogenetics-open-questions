"""Check quartet category permutations and the Pearson comparison with exact arithmetic."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb

from finite_loci import J2, J3, compressed_pair2, outlier_rule
from verify_demes import genes, quartets


def matrix(r):
    a, b, d = (1 + 2*r)/9, (1-r)/9, (2+r)/18
    return ((a,b,b),(b,d,d),(b,d,d))


def reorderings(a):
    orders = list(permutations(range(3)))
    return {tuple(a[i][j] for i in u for j in v) for u in orders for v in orders}


star, donor = F(6,25), F(23578,98415)
assert matrix(star) == tuple(tuple(F(x,225) for x in row) for row in J2)
for index,r,den in [(1,star,225),(2,donor,885735)]:
    targets = {2:reorderings(matrix(r)), 3:reorderings([[F(x,15) for x in row] for row in J3])}
    for i,j in combinations(range(len(quartets)),2):
        k = len(set(quartets[i]) & set(quartets[j]))
        cells = tuple(F(sum(g[index] for g in genes if (g[0][a]>>i)&1 and (g[0][b]>>j)&1),den)
                      for a in range(3) for b in range(3))
        assert cells in targets[k]
print("Pair laws hold for every pair of six-taxon quartets.")


def joint(m, r, rule):
    # A site chooses a scalar contrast or a constant term in the rank-one expansion.
    # Each selected contrast gives the signed coefficients of (2z-2)^k(z+2)^(m-k).
    joint_value = F(0)
    for k in range(m+1):
        t = 0
        for a in range(m+1):
            full = sum(comb(m-a,j) for j in range(m-a+1) if rule((a,j,m-a-j)))
            signed = sum((-1)**(k-i) * comb(k,i) * comb(m-k,a-i) * 2**i
                         for i in range(max(0,a-m+k),min(a,k)+1))
            t += full * signed
        joint_value += comb(m,k)*(r/2)**k*t*t
    return joint_value/9**m


for m in (3, 23, 24, 25, 48, 99):
    rule = outlier_rule(m)
    left, right = (joint(m,r,rule) for r in (star,donor))
    assert left == compressed_pair2(m,rule)[0]
    assert left > right
    if m >= 24:
        assert left - right >= (star**2-donor**2)/8 * (3*F(1,72)**24)**2
    print("Pearson pair gap at",m,"loci",float(left-right))
