#!/usr/bin/env python3
"""Independent exact witness and actual hidden-state JC-law checks.

Uses only Python's standard library. No floating point is used.
"""
from __future__ import annotations
from fractions import Fraction as F
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import json
import math

N=208677757430449


@dataclass(frozen=True)
class Q:
    a: F = F(0)
    b: F = F(0)

    def __post_init__(self):
        object.__setattr__(self,"a",F(self.a))
        object.__setattr__(self,"b",F(self.b))

    @staticmethod
    def of(x):
        return x if isinstance(x,Q) else Q(F(x))

    def __add__(self,other):
        other=Q.of(other);return Q(self.a+other.a,self.b+other.b)
    __radd__=__add__

    def __neg__(self):
        return Q(-self.a,-self.b)

    def __sub__(self,other):
        return self+-Q.of(other)

    def __rsub__(self,other):
        return Q.of(other)+-self

    def __mul__(self,other):
        other=Q.of(other)
        return Q(self.a*other.a+N*self.b*other.b,self.a*other.b+self.b*other.a)
    __rmul__=__mul__

    def __truediv__(self,other):
        other=Q.of(other);den=other.a**2-N*other.b**2
        if not den:
            raise ZeroDivisionError
        return self*Q(other.a/den,-other.b/den)

    def __rtruediv__(self,other):
        return Q.of(other)/self

    def __pow__(self,n):
        if n<0:
            return 1/(self**(-n))
        ans=Q(1)
        for _ in range(n):
            ans=ans*self
        return ans

    def sign(self):
        a,b=self.a,self.b
        if not b:return (a>0)-(a<0)
        if not a:return (b>0)-(b<0)
        if (a>0)==(b>0):return 1 if a>0 else -1
        return (1 if a>0 else -1) if a*a>b*b*N else (1 if b>0 else -1)

    def interval(self):
        lo,hi=F(14445683),F(14445684)
        x,y=self.a+self.b*lo,self.a+self.b*hi
        return min(x,y),max(x,y)


def cherry(x,y):return [x,y,x*y]


def observe(v):
    p,a,b,c,d,e,f,g,h,i,j=v
    u,w=cherry(a,b),cherry(f,g);vv,z=cherry(c,d),cherry(h,i)
    M=[[p*e*u[k]*vv[l]+(1-p)*j*w[k]*z[l] for l in range(3)] for k in range(3)]
    return M,p*a*b+(1-p)*f*g,p*c*d+(1-p)*h*i,p*a*b*c*d+(1-p)*f*g*h*i


def transition(a,x,y):return (1+3*a)/4 if x==y else (1-a)/4


def tree_law(edges,pattern):
    a,b,c,d,e=edges;g1,g2,g3,g4=pattern
    return sum((transition(e,x,y)*transition(a,x,g1)*transition(b,x,g2)*
                transition(c,y,g3)*transition(d,y,g4)/4
                for x,y in product(range(4),repeat=2)),Q())


def mixture_law(v,pattern):
    p,*edges=v
    return p*tree_law(edges[:5],pattern)+(1-p)*tree_law(edges[5:],pattern)


def fourier_monomial(edges,g):
    if g[0]^g[1]^g[2]^g[3]:return Q()
    a,b,c,d,e=edges
    ans=Q(1)
    for x,label in zip([a,b,c,d,e],[*g,g[0]^g[1]]):
        if label:ans=ans*x
    return ans


def fourier(v,g):
    return v[0]*fourier_monomial(v[1:6],g)+(1-v[0])*fourier_monomial(v[6:],g)


def walsh(values):
    out=values[:];step=1
    while step<len(out):
        for start in range(0,len(out),2*step):
            for j in range(start,start+step):
                a,b=out[j],out[j+step];out[j]=a+b;out[j+step]=a-b
        step*=2
    return out


def padd(a,b):
    c=[F(0)]*max(len(a),len(b))
    for i,v in enumerate(a):c[i]+=v
    for i,v in enumerate(b):c[i]+=v
    return c


def pscale(a,c):return [x*c for x in a]


def pmul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c


def from_normalized(left, right, q, w, r):
    """Reconstruct both classes using reciprocal coordinates and normalized weights."""
    assert 0 < q < 1 and 0 < w < 1 and 0 < r <= 1
    probs = (w, 1-w)
    norm = sum(p*math.prod(l)*math.prod(b) for p,l,b in zip(probs,left,right))
    out = [w*math.prod(left[0])*math.prod(right[0])/norm]
    for l,b,qi,wi in zip(left,right,(q,1-q),probs):
        out.extend([1/l[1],1/l[0],1/b[1],1/b[0],r*qi/wi])
    assert all(isinstance(a,F) and 0 < a <= 1 for a in out)
    M,X,Y,Z = observe(out)
    assert Z*norm == 1 and M[2][2] == r*Z
    assert Y/Z == sum(p*math.prod(l) for p,l in zip(probs,left))
    assert X/Z == sum(p*math.prod(b) for p,b in zip(probs,right))
    for i,j in product(range(3),repeat=2):
        assert M[i][j]/M[2][2] == sum(
            p*(*l,1)[i]*(*b,1)[j] for p,l,b in zip((q,1-q),left,right))
    return out


def exceptional():
    one = F(1)
    # An affine product on each side gives an identically zero polynomial.
    family = []
    for t,u in product([F(1),F(2),F(3)],[-F(1),-F(2)]):
        q = -u/(t-u)
        family.append(from_normalized(((3+t,one),(3+u,one)),
                                      ((one,3-1/u),(one,3-1/t)),q,q,F(2,3)))
    assert len(set(map(tuple,family))) == len(family)
    assert all(observe(a) == observe(family[0]) for a in family)
    _,X,Y,Z = observe(family[0])
    assert Z != X*Y
    # Equal left products but distinct left vectors, including boundary factors.
    for w in [F(1,3),F(1,2),F(2,3)]:
        case = from_normalized(((2*one,one),(one,2*one)),((one,one),(2*one,2*one)),
                               F(1,2),w,F(1,2))
        M,X,Y,Z = observe(case)
        assert Z == X*Y
        assert M[0][0]*M[2][2] != M[0][2]*M[2][0]
    # A rank-one matrix, all internal factors one, disjoint excess coordinates.
    laws = [from_normalized(((one,one),)*2,((1+one/q,one),(one,1+one/(1-q))),q,q,one)
            for q in (F(1,7),F(1,2),F(3,4))]
    assert len(set(map(tuple,laws))) == len(laws)
    assert all(observe(a) == observe(laws[0]) for a in laws)
    cases = 0
    for q0,r,x,y in product([F(1,5),F(1,2),F(4,5)],[F(1,7),one],
                            [F(0),one,F(3,2)],[F(0),F(2,3),F(3)]):
        def value(q,u,v,h):
            w = r*q+(1-r)*h
            return (w*(1+u/q)*(1+v/q)
                    +(1-w)*(1+(x-u)/(1-q))*(1+(y-v)/(1-q)))
        def corners(q):
            return [value(q,u,v,h) for u,v,h in product([0,x],[0,y],[0,1])]
        q = min(q0,1-q0)/2
        J = 1+r*(x+y)
        assert corners(q)[1::2] == [
            J+r*x*y/(1-q), J+(1-r)*y/q, J+(1-r)*x/q,
            J+(1-r)*(x+y)/q+(r*q+1-r)*x*y/q**2]
        a,b = corners(q0),corners(q)
        assert min(b) <= min(a) <= max(a) <= max(b)
        assert min(a) <= value(q0,x/2,y/3,F(4,5)) <= max(a)
        cases += 1
    return cases


def main():
    base=Path(__file__).parent
    cert=json.loads((base/'witness-exact.json').read_text())
    assert cert['radicand']==N and 14445683**2<N<14445684**2
    assert math.isqrt(N)**2!=N
    roots=[Q(F(125132567,108458514),F(-5,108458514)),Q(F(1,2)),
           Q(F(4,3)),Q(F(125132567,108458514),F(5,108458514))]
    assert all((roots[i+1]-roots[i]).sign()>0 for i in range(3))
    source=[Q(F(v)) for v in json.loads((base/'six-example.json').read_text())['parameters']]
    reference=observe(source)
    M,X,Y,Z=reference
    assert all(x.b==0 for row in M for x in row)
    M0=[[x.a for x in row] for row in M];X0,Y0,Z0=X.a,Y.a,Z.a
    delta=M0[0][0]*M0[1][1]-M0[0][1]*M0[1][0]
    assert delta==F(5453,207360000000) and Z0-X0*Y0==F(893,1728000000)
    l1=(M0[1][0]*M0[2][1]-M0[2][0]*M0[1][1])/delta
    l2=(M0[2][0]*M0[0][1]-M0[0][0]*M0[2][1])/delta
    assert (l1,l2)==(F(3,50),F(-17,150))
    A=[-l2,-l1];A2=pmul(A,A);du=[[M0[0][k],-M0[1][k]] for k in range(3)]
    quartic=padd(pmul(padd([0,X0],pscale(A2,-1)),pmul(du[2],du[2])),
                  pmul(pmul(padd(pscale(A2,Y0),[0,-Z0]),du[0]),du[1]))
    factored=pscale(pmul(pmul([-1,2],[-4,3]),[144403814,-375397701,162687771]),
                    F(-323,83980800000000000000000))
    assert quartic==factored and quartic[-1]!=0
    assert len(set(roots))==4
    for root in roots:
        assert sum((coef*root**k for k,coef in enumerate(quartic)),Q())==Q()
    patterns=list(product(range(4),repeat=4))
    expected=[mixture_law(source,g) for g in patterns]
    assert sum(expected,Q())==Q(1)
    assert all(x.sign()>0 for x in expected)
    candidates=[[Q(F(a),F(b)) for a,b in row] for row in cert['candidates']]
    admissible=[];checks=0;strict_interval_bounds=0
    for k,(values,(i,j)) in enumerate(zip(candidates,cert['root_pairs'])):
        assert all(x.sign()!=0 for x in values) and (1-values[0]).sign()!=0
        assert observe(values)==reference
        assert (values[1]/values[2],values[6]/values[7])==(roots[i],roots[j])
        biological=(values[0].sign()>0 and (1-values[0]).sign()>0 and
                    all(x.sign()>0 and (1-x).sign()>=0 for x in values[1:]))
        if biological:
            admissible.append(k)
            # This exact rational endpoint proof matches the Lean inequality proof.
            for x in values:
                lo,hi=x.interval()
                assert 0<lo<=hi<1
                strict_interval_bounds+=1
        law=[mixture_law(values,g) for g in patterns]
        assert law==expected
        transform=walsh(law)
        assert transform==[fourier(values,g) for g in patterns]
        checks+=len(patterns)
    assert admissible==[1,3,4]
    assert candidates[0][0].interval()[1]<0
    assert candidates[2][-1].interval()[0]>1
    assert candidates[5][0].interval()[0]>1
    good=[]
    for k in admissible:
        v=candidates[k]
        good += [tuple(v),tuple([1-v[0],*v[6:],*v[1:6]])]
    assert len(set(good))==6
    print(json.dumps({"exceptional_corner_checks":exceptional(),
                      "literal_JC_pattern_equalities":checks,
                      "independent_Walsh_comparisons":checks,
                      "exact_quartic_factorizations":1,
                      "exact_root_count":4,
                      "unordered_candidates":len(candidates),
                      "positive_ordered_preimages":len(set(good)),
                      "strict_rational_parameter_enclosures":strict_interval_bounds,
                      "arithmetic":"Fractions in Q(sqrt(208677757430449)); no floating point"},indent=2))


if __name__=='__main__':main()
