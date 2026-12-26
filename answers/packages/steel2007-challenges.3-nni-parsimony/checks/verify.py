"""Rational certificates and an independent graph-score comparison."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

TABLE = [(4,20,44,22), (20,50,116,61), (50,75,188,104), (75,91,255,150)]


def join(m, n, p):
    a,w = m
    b,v = n
    amb = (1-a-w)*v + w*(1-b-v) + a*b
    wrong = w*v + w*b + a*v
    return amb, p*(1-amb) + (1-2*p)*wrong


def gap(messages, q):
    s = [1-a for a,w in messages]
    x,y,z,t = [1-2*w/(1-a) for a,w in messages]
    return s[0]*s[1]*s[2]*s[3]*(x*y+z*t-(1-2*q)*(x*z+y*t))/4


def boxes():
    floors = [286, 869, 1202, 755]
    for raw, floor in zip(TABLE, floors, strict=True):
        l,h,A,W = (F(x,1000) for x in raw)
        corners=list(product((0,A),(0,W)))
        for u,v,q in product(corners,corners,(l,h)):
            a,w=join(u,v,q)
            assert 0 <= a <= A and 0 <= w <= W
        L,H=1-2*W/(1-A),1-2*l
        g=(1-A)**4*min(x*y+z*t-H*(x*z+y*t)
                for x,y,z,t in product((L,H),repeat=4))/4
        assert g > F(floor, 100000) > F(1, 500)
        assert g == (1-A)**4 * min(2*(1-H)*L*L, H*(2*L-L*L-H*H)) / 4
        print("p range",l,h,"certified gap",g)
    cap = F(1, 64)
    assert 2*F(5, 4) + 9*cap <= 3
    assert 1+(F(25, 16)+F(15, 2))*cap <= F(5, 4)
    assert (1-F(17, 4)*cap)**4 >= F(3, 4)
    assert F(3, 4)-F(25, 128) >= F(1, 2)
    assert F(3, 8)-F(25, 128) >= F(1, 8)


def threshold():
    def polynomial(y):
        return 8*y**5 + 44*y**4 + 68*y**3 + 15*y**2 - 22*y - 9

    def rate(y):
        h = (2*y*y+6*y+3)/(2*(y*y+4*y+2))
        return (1-h)/2

    a, b = F("0.55899719920"), F("0.55899719921")
    assert polynomial(a) < 0 < polynomial(b)
    assert F("0.116412549225") < rate(b) < rate(a) < F("0.116412549226")
    print("Threshold lies between", rate(b), "and", rate(a))


def perfect_witness():
    # Outward rounding bounds the rational denominators at large fringe depth.
    scale = 10**40

    def down(x):
        return F((x * scale) // 1, scale)

    def up(x):
        return -down(-x)

    h = 1 - 2*F(3, 25)
    a = b = F(1)
    c = d = h
    for _ in range(31):
        assert 0 < c <= d and 0 < a <= b <= 1
        a, b, c, d = (
            down(2*a - 3*b*b/2 + c*c/2),
            up(2*b - 3*a*a/2 + d*d/2),
            down(h*(2-b)*c),
            up(h*(2-a)*d),
        )
    assert 0 < c <= d and 0 < a <= b <= 1
    lower = h*(2*a*c - d*d - (h*b)**2)/4
    upper = h*(2*b*d - c*c - (h*a)**2)/4
    assert F("-0.000242") < lower <= upper < F("-0.000241")
    print("At p = 3/25 and depth 31, mean gap lies in (-0.000242, -0.000241)")


def brute_force():
    # Six leaves, two central vertices and two internal fringe roots.
    edge=[(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(4,8),(4,9)]
    alt=[(0,1),(0,2),(0,4),(1,3),(1,5),(2,6),(2,7),(4,8),(4,9)]
    leaves=[3,5,6,7,8,9]
    internal=[0,1,2,4]
    @lru_cache(None)
    def score(tips, alternate):
        states=dict(zip(leaves,tips))
        ar=alt if alternate else edge
        scores=[]
        for values in product((0,1),repeat=4):
            states.update(zip(internal,values))
            scores.append(sum(states[i]!=states[j] for i,j in ar))
        return min(scores)
    rates=[F(x,1000) for x in (12,20,15,3,5,70,89,12,10)]
    expectation=0
    for mask in product((0,1),repeat=len(edge)):
        states={0:0}
        prob=1
        for (u,v),p,x in zip(edge,rates,mask):
            states[v]=states[u]^x
            prob*=p if x else 1-p
        tips=tuple(states[i] for i in leaves)
        expectation+=prob*(score(tips,True)-score(tips,False))
    m=[join((0,rates[5]),(0,rates[6]),rates[1]),(0,rates[2]),
       join((0,rates[7]),(0,rates[8]),rates[3]),(0,rates[4])]
    assert expectation == gap(m,rates[0])
    print("Graph-score mean", expectation)


if __name__=='__main__':
    boxes()
    threshold()
    perfect_witness()
    brute_force()
