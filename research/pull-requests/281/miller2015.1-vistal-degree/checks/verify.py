#!/usr/bin/env python3
"""Exact independent coordinate/path checks and small symbolic regressions. No Lean execution."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import json,subprocess,sys
import sympy as s

ROOT=Path(__file__).resolve().parents[1]

def sqrt_fraction(q):
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    assert a*a==q.numerator and b*b==q.denominator
    return F(a,b)

def witness(k):
    x,y=F(3,5),F(4,5)
    rs=[F(1)];ys=[]
    for j in range(k):
        a=1+rs[-1];t=F(1,20*(j+2))
        yi=2*t*a/(1-t*t);ri=(1+t*t)*a/(1-t*t)
        assert ri*ri==a*a+yi*yi and 0<yi<1
        ys.append(yi);rs.append(ri)
    return x,y,list(reversed(ys)),list(reversed(rs))

def breakpoints(rs):
    a,b=F(1),F(0);ts=[F(0)]
    for r in rs[1:]:
        cut=1/(1+r);lam=(cut-b)/a
        assert ts[-1]<lam<1
        ts.append(lam);a,b=a*(1+r)/r,(b*(1+r)-1)/r
    assert a+b==1
    return ts+[F(1)]

def position(x,y,ys,rs,lam,height):
    k=len(ys);v=[F(0)]*(2*(k+1)+1);t=lam
    for i,yi in enumerate(ys):
        v[2*i+1]=t*yi
        if t*(1+rs[i+1])<=1:
            v[2*i]=t*(1+rs[i+1]);v[-1]=height
            return v
        v[2*i]=1;t=(t*(1+rs[i+1])-1)/rs[i+1]
    v[2*k]=t*x;v[2*k+1]=t*y;v[-1]=height
    return v

def in_cell(v,i,k):
    assert all(0<=c<=1 for c in v)
    assert all(v[2*j]==1 for j in range(i))
    assert all(v[2*j]==v[2*j+1]==0 for j in range(i+1,k+1))

def metric_checks():
    paths=segments=0
    for k in range(13):
        x,y,ys,rs=witness(k);r=rs[0];b=F(1,2);c=F(1,8*(k+2));h=r/F(4*(k+2))
        assert 0<h<F(1,2) and b*h==c*r
        times=breakpoints(rs)
        for factor in [F(1,2),F(1),F(2)]:
            z=factor*h;cut=(b*z-c*r)/(b+r);edge=max(F(0),cut)
            assert (cut>0)==(factor>1) and 0<=edge<1
            vertices=[position(x,y,ys,rs,t,(1-t)*edge+t*z) for t in times]
            assert all(v==0 for v in vertices[0][:-1]) and vertices[0][-1]==edge
            assert vertices[-1][2*k]==x and vertices[-1][2*k+1]==y and vertices[-1][-1]==z
            speed2=r*r+(z-edge)*(z-edge)
            for i,(p,q) in enumerate(zip(vertices,vertices[1:])):
                in_cell(p,i,k);in_cell(q,i,k)
                dist2=sum((a-b)**2 for a,b in zip(p,q))
                assert dist2==(times[i+1]-times[i])**2*speed2
                segments+=1
            assert sum(times[i+1]-times[i] for i in range(len(times)-1))==1
            paths+=1
    return {'exact_reconstructed_paths':paths,'exact_euclidean_segment_identities':segments,
            'maximum_cube_dimension_checked':15,'crossing_regimes':['below','on','above']}

def polynomial_checks():
    X,x,y,u,t=s.symbols('X x y u t')
    p=X**2-x*x-y*y;records=[]
    for k in range(3):
        assert s.degree(p,X)==2**(k+1)
        records.append({'depth':k,'height_degree':int(s.degree(p,X)),
                        'total_degree':int(s.Poly(p).total_degree()),'monomials':len(s.Poly(p).terms())})
        if k==1:
            q=x*x+y*y
            assert s.expand(p-((X*X-t*t-1-q)**2-4*q))==0
            factors=s.factor_list(p)[1]
            assert len(factors)==1 and factors[0][1]==1
        if k<2:
            fresh=t if k==0 else s.Symbol('t2')
            p=s.resultant(p.subs(X,u),X**2-(1+u)**2-fresh*fresh,u).expand()
    return records

def main():
    subprocess.run([sys.executable,str(ROOT/'checks/generate_submission.py'),'--check'],check=True)
    result={'status':'pass','arithmetic':'exact rational and symbolic','lean_compiled':False,
            'metric':metric_checks(),'polynomials':polynomial_checks()}
    (ROOT/'checks/results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
