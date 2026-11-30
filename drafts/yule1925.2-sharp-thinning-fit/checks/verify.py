from fractions import Fraction as F
from itertools import product

R = [F(i, 8) for i in range(1, 9)]
def pgf(x, z):
    return x*z/(1-(1-x)*z)

count = 0
for x,p,z in product(R,R,[F(i,8) for i in range(9)]):
    d = p+(1-p)*x
    y,w = x/d,p/d
    assert pgf(x,1-p+p*z) == 1-w+w*pgf(y,z)
    assert p*y/(1-(1-p)*y) == x
    count += 1
print("rational PGF/inverse checks", count)

count = 0
for a,b in product(range(1,8),repeat=2):
    if a >= b:
        continue
    m,M = F(a*a),F(b*b)
    for i in range(17):
        u = m+(M-m)*F(i,16)
        assert (M-u)*(u-m)/(u*(M-m)) <= F(b-a,b+a)
        for j in range(17):
            H = m+(M-m)*F(j,16)
            assert max(H-u,0) <= (M-u)*(H-m)/(M-m)
            count += 1
print("rational TV envelope checks", count)
