from fractions import Fraction as Q
from itertools import combinations

def cut(s,i,j):
    return int((i in s)!=(j in s))

for k in range(3,11):
    S=[{i for i in range(k) if (mask>>i)&1}
       for mask in range(1,(1<<k)-1)]
    for i,j in combinations(range(k),2):
        assert sum(cut(s,i,j) for s in S)==2**(k-2)*sum(cut({a},i,j) for a in range(k))
    print("balanced cut identity, degree",k)

# Three-leaf exact fit and quartet exact signed fit.
assert (Q(1)+Q(1)-Q(4))/2==-1
pairs=list(combinations(range(4),2))
D={ij:Q(3) if ij in [(0,1),(2,3)] else Q(5,2) for ij in pairs}
for i,j in pairs:
    assert D[i,j]==Q(3)+Q(-1,2)*cut({0,1},i,j)
assert all(D[min(i,j),max(i,j)]+D[min(j,k),max(j,k)]>D[min(i,k),max(i,k)]
           for i in range(4) for j in range(4) for k in range(4) if len({i,j,k})==3)
sums=[D[0,1]+D[2,3],D[0,2]+D[1,3],D[0,3]+D[1,2]]
assert sums==[6,5,5]
print("exact examples checked")
