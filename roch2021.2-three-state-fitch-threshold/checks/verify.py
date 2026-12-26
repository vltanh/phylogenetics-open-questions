#!/usr/bin/env python3
"""Independent finite and symbolic checks. No Lean compiler is invoked.

Literal subset sums and hidden-state enumeration are independent of the five
coordinate map. Fractions are exact throughout; decimal output is only display.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import sympy as S

ROOT = Path(__file__).resolve().parents[1]
MASKS = tuple(range(1, 8))


def fitch(a, b):
    return (a & b) or (a | b)


def law(m, root=0):
    x, y, z, d, e = m
    out = {}
    for a in MASKS:
        k = a.bit_count()
        yes = a & (1 << root)
        out[a] = (x + 2*d/3 if yes else x-d/3) if k == 1 else (
            (y+e/3 if yes else y-2*e/3) if k == 2 else z)
    return out


def ch(theta, a, b):
    return (1+2*theta)/3 if a == b else (1-theta)/3


def literal_merge(theta, m):
    child = {a: sum(ch(theta, 0, root)*law(m, root)[a]
                    for root in range(3)) for a in MASKS}
    out = {a: 0 for a in MASKS}
    for a, b in product(MASKS, repeat=2):
        out[fitch(a, b)] += child[a]*child[b]
    return out


def step(t, m):
    x, y, z, d, e = m
    return (
        x*x+4*x*y+2*x*z+2*y*y+2*t*t*(d*d+2*d*e-e*e)/9,
        2*x*x+y*y+2*y*z+2*t*t*(e*e-d*d)/9,
        6*x*y+z*z-4*t*t*d*e/3,
        2*t*((x+2*y+z)*d+(x+y)*e)+t*t*(d*d+2*d*e+2*e*e)/3,
        2*t*(x*d+(y+z)*e)-t*t*(2*d*d+e*e)/3,
    )


def good(m):
    x, y, z, d, e = m
    p = law(m)
    return (min(p.values()) >= 0 and sum(p.values()) == 1 and
            0 <= e <= d and y <= 2*x and F(1,4) <= x+y)


def hidden_state_law(theta, depth):
    """Sum full hidden assignments, then inspect only leaves and apply Fitch."""
    count = 2**(depth+1)-1
    out = {a: F(0) for a in MASKS}
    histories = 0
    for hidden in product(range(3), repeat=count-1):
        states = (0,)+hidden
        weight = F(1)
        for i in range(1, count):
            weight *= ch(theta, states[(i-1)//2], states[i])
        sets = [0]*count
        for i in range(2**depth-1, count):
            sets[i] = 1 << states[i]
        for i in range(2**depth-2, -1, -1):
            sets[i] = fitch(sets[2*i+1], sets[2*i+2])
        out[sets[0]] += weight
        histories += 1
    return out, histories


def symbolic_checks():
    x,y,z,d,e,t,r,v,a,c,w = S.symbols('x y z d e t r v a c w')
    m=(x,y,z,d,e)
    out=literal_merge(t,m)
    rec=step(t,m)
    expected=law(rec)
    for k in MASKS:
        assert S.expand(out[k]-expected[k]) == 0
    U=x+y
    assert S.expand((rec[0]+rec[1]-(2*U-3*U*U-2*x*y+4*t*t*d*e/9)).subs(z,1-3*x-3*y)) == 0
    assert S.expand(rec[3]-rec[4]-(2*t*(2*y*d+x*e+z*(d-e))+t*t*(d*d+2*d*e/3+e*e))) == 0
    assert S.expand(2*rec[0]-rec[1]-(8*x*y+3*y*y+2*z*(2*x-y)+t*t*(6*d*d+8*d*e-6*e*e)/9)) == 0
    assert S.expand(rec[4]-(S.Rational(2,3)*t*d*(3*x-t*d)+S.Rational(1,3)*t*e*(6*y+6*z-t*e))) == 0
    cubic=2*r**3+3*r*r+r-2
    D=5+2*r-2*r*r
    eq=(1/D,r/D,(2-r-2*r*r)/D,0,0)
    eqout=step(t,eq)
    assert S.factor(eqout[0]-eq[0]) == 0
    assert S.factor(eqout[1]-eq[1]+cubic/D**2) == 0
    assert S.factor(eqout[2]-eq[2]-3*cubic/D**2) == 0
    RD=1+4*v+2*v*v
    RH=(1-2*r)*(v+r)-4*r
    factor=(v-r)*(2*c+a*RH)/(a*RD+2*c)
    rs=(a*(2+v*v)+2*c*v)/(a*RD+2*c)
    assert S.factor((rs-r-factor)*(a*RD+2*c)+a*cubic) == 0
    cert=(v-S.Rational(1,3))*(S.Rational(49,25)*(v+S.Rational(1,3))+S.Rational(563,150))+(S.Rational(7,12)-r)*(2*v+3+2*(r+S.Rational(7,12)))+S.Rational(11,600)
    assert S.expand(RH+S.Rational(49,50)*RD-cert) == 0
    xx,yy,zz=eq[:3]
    kappa=2*(xx+2*yy+zz+xx*w)
    assert S.factor(2*(xx+yy)+2*w*(yy+zz)-kappa*w+2*(w*w+(1+r)*w-(1+r))/D) == 0
    M=S.Matrix(rec[3:]).jacobian([d,e]).subs({d:0,e:0})
    assert all(S.expand(v)==0 for v in M-t*S.Matrix([[2*(x+2*y+z),2*(x+y)],[2*x,2*(y+z)]]))
    # The equation for U is exactly a logistic map on the blind slice.
    cc=3+2*v/(1+v)**2
    assert S.factor((2*U-3*U**2-2*x*y-(2*U-cc*U**2)).subs(y,v*x)) == 0
    return 19


def rational_checks():
    messages=[]
    for aa in range(1,17):
        for bb in range(17-aa):
            x,y,z=F(aa,48),F(bb,48),1-F(aa+bb,16)
            for dp,ep in product([F(0),F(1,2),F(1),F(2),F(3)],
                                 [F(0),F(1,4),F(1,2),F(1),F(3,2)]):
                m=(x,y,z,dp*x,ep*y)
                if good(m): messages.append(m)
    count=0
    thetas=[F(0),F(1,2),F(3,4),F(4,5),F(1)]
    for m,t in product(messages,thetas):
        out=step(t,m)
        assert good(out)
        assert literal_merge(t,m)==law(out)
        for w in (F(1,2),F(2,3),F(1)):
            assert out[3]+w*out[4] >= t*(m[3]+w*m[4])/12
        count += 1
    # Neutral entry and rational contraction certificates (no cubic assumption).
    ratios=0
    for m in messages[::11]:
        x,y,z=m[:3]
        B=step(F(1), (x,y,z,F(0),F(0)))
        assert F(1,3) <= B[1]/B[0] <= 2
    for r,v,a,c in product([F(29,50),F(7,12)],
                            [F(1,3)+F(5*i,30) for i in range(11)],
                            [F(1,12),F(1,4),F(1,3)],
                            [F(0),F(1,8),F(1,4)]):
        DD=1+4*v+2*v*v
        HH=(1-2*r)*(v+r)-4*r
        assert abs((2*c+a*HH)/(a*DD+2*c))<=F(49,50)
        ratios += 1
    return len(messages),count,ratios


def bisect_root(f,lo,hi,n=100):
    assert f(lo)<0<f(hi)
    for _ in range(n):
        mid=(lo+hi)/2
        if f(mid)<0:lo=mid
        else:hi=mid
    return lo,hi


class I:
    def __init__(self,a,b=None): self.a,self.b=F(a),F(a if b is None else b)
    def __add__(self,o):
        if not isinstance(o,I):o=I(o)
        return I(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return I(-self.b,-self.a)
    def __sub__(self,o):return self+-I(o) if not isinstance(o,I) else self+-o
    def __rsub__(self,o):return I(o)+-self
    def __mul__(self,o):
        if not isinstance(o,I):o=I(o)
        p=[self.a*o.a,self.a*o.b,self.b*o.a,self.b*o.b]
        return I(min(p),max(p))
    __rmul__=__mul__
    def inv(self):
        assert self.a*self.b>0
        return I(1/self.b,1/self.a)
    def __truediv__(self,o):return self*(o.inv() if isinstance(o,I) else I(o).inv())
    def __rtruediv__(self,o):return I(o)*self.inv()
    def display(self):return [float(self.a),float(self.b)]


def algebraic_intervals():
    lo,hi=bisect_root(lambda r:2*r**3+3*r*r+r-2,F(29,50),F(7,12))
    wlo,_=bisect_root(lambda w:w*w+(1+lo)*w-(1+lo),F(1,2),F(1))
    _,whi=bisect_root(lambda w:w*w+(1+hi)*w-(1+hi),F(1,2),F(1))
    r,w=I(lo,hi),I(wlo,whi)
    DD=5+2*r-2*r*r
    k=2*(3+r-2*r*r+w)/DD
    theta=1/k
    q=(1+2*theta)/3
    assert F(762400284233,10**12)<theta.a<theta.b<F(762400284234,10**12)
    assert F(841600189488,10**12)<q.a<q.b<F(841600189489,10**12)
    return {"r":r.display(),"w":w.display(),"kappa":k.display(),
            "theta_star":theta.display(),"q_star":q.display(),
            "theta_rational_enclosure":["762400284233/10^12","762400284234/10^12"],
            "q_rational_enclosure":["841600189488/10^12","841600189489/10^12"]}


def main():
    identities=symbolic_checks()
    states,cases,ratios=rational_checks()
    histories=0
    for t,dep in product([F(0),F(1,4),F(1,2),F(3,4),F(4,5),F(1)],range(3)):
        out,n=hidden_state_law(t,dep)
        m=(F(1,3),F(0),F(0),F(1),F(0))
        for _ in range(dep):m=step(t,m)
        assert out==law(m)
        histories+=n
    result={"status":"passed", "symbolic_identities":identities,
            "physical_messages":states,"exact_message_channel_cases":cases,
            "neutral_contraction_rational_cases":ratios,
            "hidden_state_histories":histories,
            "intervals":algebraic_intervals(),
            "lean_compiled":False,
            "scope":"Exact finite/symbolic checks supplement the hand proof; they do not certify Lean elaboration."}
    (ROOT/'checks/results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
