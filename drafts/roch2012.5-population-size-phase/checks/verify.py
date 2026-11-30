#!/usr/bin/env python3
"""Independent mathematical and package checks (no Lean compilation)."""
from fractions import Fraction as F
from pathlib import Path
import json, re, sys
import mpmath as mp
import sympy as s
from certified import Interval, exp_interval, values, certificate
mp.mp.dps=110

def m(v):return mp.mpf(v.numerator)/v.denominator if isinstance(v,F) else mp.mpf(v)
def formula(th,x,z):
    q=mp.exp(-th*x)
    e=th*x*q/(1+th) if z==th else th*(mp.exp(-z*x)-q)/((1+z)*(th-z))
    return e+q/3*(1+1/(1+z)+1/(1-z))

def independent_integral(th,x,z):
    q=mp.exp(-th*x)
    early=mp.quad(lambda u:th*mp.exp(-th*u)*mp.exp(z*(u-x))/(1+z),[0,x])
    root=q/3*(1+mp.quad(lambda w:mp.exp(-(1+z)*w),[0,mp.inf])+
        mp.quad(lambda w:mp.exp(-(1-z)*w),[0,mp.inf]))
    return early+root

def enclosed(v,I):
    assert m(I.lo)<=v<=m(I.hi),(mp.nstr(v,20),mp.nstr(m(I.lo),20),mp.nstr(m(I.hi),20))

def run():
    count=0
    th,x,z=s.symbols('theta x z',positive=True)
    q=s.exp(-th*x)
    phi=th*(s.exp(-z*x)-q)/((1+z)*(th-z))+q*(3-z*z)/(3*(1-z*z))
    assert s.simplify(phi.subs(z,0)-1)==0
    assert s.simplify(s.diff(phi,z).subs(z,0)-((1-q)/th-x-(1-q)))==0
    roch=(3*s.exp(-z*x)-z*z*s.exp(-x))/(3*(1-z*z))
    assert s.simplify(phi.subs(th,1)-roch)==0
    Interval.bits=256
    for th0 in [F(1,4),F(1,2),F(1),F(3,2),F(2),F(3),F(5)]:
      for x0 in [F(1,8),F(1,2),F(2),F(8)]:
       for z0 in [F(1,8),F(1,2),F(7,8)]:
        a,b=values(th0,x0,z0)
        enclosed(formula(m(th0),m(x0),m(z0)),a)
        if z0==th0:
            qq=mp.exp(-m(th0)*m(x0))
            der=-m(th0)*qq*(m(x0)/(1+m(th0))**2+m(x0)**2/(2*(1+m(th0))))+qq/3*(-1/(1+m(th0))**2+1/(1-m(th0))**2)
        else:der=mp.diff(lambda zz:formula(m(th0),m(x0),zz),m(z0))
        enclosed(der,b);count+=1
    integrals=0
    for th0 in [mp.mpf('0.5'),mp.mpf('1'),mp.mpf('2'),mp.mpf('3')]:
      for x0 in [mp.mpf('0.5'),mp.mpf('4')]:
       for z0 in [mp.mpf('0.25'),mp.mpf('0.5'),mp.mpf('0.8')]:
        assert abs(formula(th0,x0,z0)-independent_integral(th0,x0,z0))<mp.mpf('1e-95')
        integrals+=1
    certs=0;table=[]
    for th0 in [F(1,2),F(1),F(3,2),F(2),F(3),F(5)]:
      for x0 in [F(1,2),F(2),F(8)]:
        c=certificate(th0,x0,steps=64,bits=320)
        lo,hi=map(F,c['tilt_interval']);L,U=map(F,c['coefficient_interval'])
        assert F(c['left_derivative'][1])<0<F(c['right_derivative'][0])
        zz=mp.findroot(lambda zz:mp.diff(lambda t:formula(m(th0),m(x0),t),zz),(m(lo),m(hi)),solver='anderson')
        v=formula(m(th0),m(x0),zz)
        assert m(lo)<=zz<=m(hi) and m(L)<=v<=m(U)
        certs+=1
        if x0==8:
            qq=mp.exp(-m(th0)*m(x0));R=qq/3+2*mp.sqrt(qq/3*(1-2*qq/3))
            table.append({'theta':str(th0),'x':str(x0),'steac_exponent':mp.nstr(-mp.log(v),14),'plurality_exponent':mp.nstr(-mp.log(R),14)})
    phases=0
    for th0 in [mp.mpf('0.25'),mp.mpf('0.5'),mp.mpf('1'),mp.mpf('1.5')]:
        zz=2*th0/(th0+2);A=th0/((1+zz)*(th0-zz));B=(1+1/(1+zz)+1/(1-zz))/3
        xx=max(1,mp.log(6*A)/(zz-th0/2),mp.log(6*B)/(th0/2))+1
        yy=mp.exp(-th0*xx/2);qq=yy*yy
        assert formula(th0,xx,zz)<=yy/3<qq/3+2*mp.sqrt(qq/3*(1-2*qq/3));phases+=1
    for xx in [F(64),F(65),F(128),F(1024)]:
        assert 8192*(2+64*xx)<=3*xx**4
    for th0 in [mp.mpf('2.1'),mp.mpf('3'),mp.mpf('5')]:
        xx=max(1,mp.log(16)/(th0/2-1))+1;u=mp.exp(-xx);q0=mp.exp(-th0*xx)
        R=q0/3+2*mp.sqrt(q0/3*(1-2*q0/3))
        for zz in [mp.mpf('0.01'),mp.mpf('0.5'),mp.mpf('0.99'),mp.mpf('0.999999')]:
            assert R<=u/8<15*u/32<=formula(th0,xx,zz);phases+=1
    xx=mp.mpf(64);zz=1-1/(64*xx);uu=mp.exp(-xx);qq=uu*uu
    assert formula(mp.mpf(2),xx,zz)<35*uu/32<9*uu/8<=qq/3+2*mp.sqrt(qq/3*(1-2*qq/3));phases+=1
    # Exact rational certificate for the new finite-length reversal witness.
    tw,xw,zw=F(201,100),F(8),F(199,200)
    Aw=tw/((1+zw)*(tw-zw));Bw=(1+1/(1+zw)+1/(1-zw))/3
    ew=exp_interval(F(-199,25));qw=exp_interval(F(-402,25));uw=exp_interval(F(-201,25))
    witness_checks=[
        F(20000,7)<F(1957,720)**8*F(24,25),
        F(100000000,11)<F(1957,720)**16*F(27,25),
        F(68,25)**8*F(25,24)<3125,
        0<=Aw<=1,
        Bw<=68,
        F(7,20000)+68*F(11,100000000)<F(9,25000),
        F(9,8)*F(8,25000)==F(9,25000),
        ew.hi<F(7,20000),
        qw.hi<F(11,100000000),
        F(8,25000)<uw.lo,
        values(tw,xw,zw)[0].hi<F(9,8)*uw.lo,
    ]
    assert all(witness_checks),witness_checks
    summary={'symbolic_identities':3,'enclosed_mgf_and_derivative_pairs':count,
        'independent_integral_checks':integrals,'certified_minimum_enclosures':certs,
        'phase_certificate_checks':phases,'exact_boundary_polynomial_checks':4,
        'exact_interior_witness_checks':len(witness_checks),
        'example_table':table,'lean_compiled':False}
    print(json.dumps(summary,indent=2))
    return summary
if __name__=='__main__':run()
