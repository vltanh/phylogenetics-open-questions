"""Exact finite sanity checks; the general proof is in docs/paper.tex."""
from itertools import combinations
from fractions import Fraction as F
from math import comb

# One inter-block coordinate suffices by permutation symmetry.
count = 0
for k in range(4, 13):
    for s in range(2, k - 1):
        subsets = list(combinations(range(k), s))
        for i, j in combinations(range(k), 2):
            lhs = sum((i in S) != (j in S) for S in subsets)
            assert lhs == 2 * comb(k - 2, s - 1)
            count += 1

# Nonmetric three-taxon case: all binary topology choices coincide.
d12, d13, d23 = map(F, (3, 1, 1))
w = [(d12+d13-d23)/2, (d12+d23-d13)/2, (d13+d23-d12)/2]
assert w == [F(3,2), F(3,2), F(-1,2)]

# Metric square with opposite pairs 12 and 34. Signed 12|34 is exact,
# but every nonnegative tree metric obeys the four-point condition.
pairs = list(combinations(range(4), 2))
split = {0, 1}
d = {ij: F(2 if ij in [(0,1),(2,3)] else 1) for ij in pairs}
for i, j in pairs:
    assert d[i,j] == 2 - int((i in split) != (j in split))
for i,j,k in combinations(range(4),3):
    a,b,c = d[i,j],d[i,k],d[j,k]
    assert max(a,b,c)*2 <= a+b+c
sums = [d[0,1]+d[2,3], d[0,2]+d[1,3], d[0,3]+d[1,2]]
assert sums.count(max(sums)) == 1
print(f"PASS: {count} cut-coordinate identities and two exact counterexamples")
