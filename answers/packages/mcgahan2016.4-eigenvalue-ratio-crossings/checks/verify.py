#!/usr/bin/env python3
"""Independent symbolic/numerical and package checks. Does not invoke Lean.

Requires sympy and mpmath. Numerical sampling illustrates, and does not prove,
the universal theorem. All symbolic residuals are checked exactly.
"""
from pathlib import Path
from functools import lru_cache
import json
import re
import sympy as sp
import mpmath as mp

BASE=Path(__file__).resolve().parents[1]
mp.mp.dps=70
counts={}


def check(name, truth):
    if not truth:
        raise AssertionError(name)
    counts[name]=counts.get(name,0)+1


def symbolic():
    z,beta,u,H=sp.symbols('z beta u H')
    d=1+z
    m=2*(u*d-1)+3*beta*u/d
    n=2*beta*u**2*(u-1)/d
    J=-m*H-n
    diff=lambda f:sp.diff(f,z)*beta*u+sp.diff(f,beta)*(-2*z*beta*u)+sp.diff(f,u)*H+sp.diff(f,H)*J
    K=diff(J)
    C=H*(2*d+3*beta/d)+beta*u**2*((1-z)/d+4*(u-1)/(u*d)+3*(1-z*z-beta)/d**2)
    residual=sp.factor(H*K-J**2+C*H**2+n*(2*(u-1)+2*beta*u/d)*H+n**2)
    check('exact log-concavity certificate',residual==0)
    x,u,H,J,K=sp.symbols('x u H J K')
    F2=(2*J+x*K)/u-(2*H**2+3*x*H*J)/u**2+2*x*H**3/u**3
    certificate=x/(H*u)*(H*K-J**2)-x*J**2/(H*u)+x*H*J/u**2
    residual=sp.factor((F2-certificate)*H*u**3-2*(J*u-H**2)*((H+x*J)*u-x*H**2))
    check('exact auxiliary critical certificate',residual==0)
    x,y,A,z=sp.symbols('x y A z')
    check('exact entropy identity',sp.factor((1+z)*(x*(1+A)/(1+z)-y)-(x*A-y*z-(y-x)))==0)
    B,y,Y,u,U,x=sp.symbols('B y Y u U x')
    L=Y*u/(B*y*U)-1
    E=x*u/y; EB=B*x*U/Y
    check('exact elasticity reduction',sp.factor(L-(E/EB-1))==0)
    rhs=(1/B-1)*(Y/y)*(u/U)+B-1
    check('exact source RHS symmetry',sp.factor(rhs+(B-1)*L)==0)
    Rprime=(u*Y-y*U*B)/Y**2
    check('exact ratio derivative factor',sp.factor(Rprime-B*y*U/Y**2*L)==0)


def logcosh(t):
    return abs(t)+mp.log1p(mp.exp(-2*abs(t)))-mp.log(2)


@lru_cache(maxsize=20000)
def transport(a,b,x):
    if x==0:
        return mp.mpf(0)
    c=(1+a)/(1+b)
    low=x; high=c*x
    target=x+logcosh(a*x)
    y=(low+high)/2
    for _ in range(220):
        f=y+logcosh(b*y)-target
        if abs(f)<mp.mpf('1e-62')*(1+abs(target)):
            return y
        if f>0: high=y
        else: low=y
        step=y-f/(1+b*mp.tanh(b*y))
        y=step if low<step<high else (low+high)/2
    raise AssertionError('inverse iteration failed')


def quantities(a,b,x):
    y=transport(a,b,x)
    A=a*mp.tanh(a*x); z=b*mp.tanh(b*y)
    u=(1+A)/(1+z); beta=b*b-z*z; d=1+z
    H=(a*a-A*A-beta*u*u)/d
    m=2*(u*d-1)+3*beta*u/d
    n=2*beta*u*u*(u-1)/d
    J=-m*H-n
    dm=H*(2*d+3*beta/d)+beta*u*u*(2-6*z/d-3*beta/d**2)
    dn=2*((-2*z*beta*u)*u*u*(u-1)+beta*(2*u*H*(u-1)+u*u*H))/d-2*beta*u*u*(u-1)*(beta*u)/d**2
    K=-dm*H-m*J-dn
    F=x*H/u
    Fp=(H+x*J)/u-x*H*H/(u*u)
    if x:
        E=x*u/y
        Ep=(u/y)*(F-(E-1))
    else:
        E=mp.mpf(1); Ep=(a*a-b*b)/2
    return y,u,H,J,K,E,F,Fp,Ep


def bisect(f,left,right,steps=160):
    fl=f(left); fr=f(right)
    if fl==0:return left
    if fr==0:return right
    if fl*fr>=0:raise AssertionError('not bracketed')
    for _ in range(steps):
        middle=(left+right)/2; fm=f(middle)
        if fm==0:return middle
        if fl*fm<0:right=middle
        else:left=middle;fl=fm
    return (left+right)/2


def numerical():
    cases=[('0.8','0.4'),('0.99','0.01'),('0.2','0.199'),('0.001','0.00001'),('0.999','0.99')]
    summaries=[]
    for aa,bb in cases:
        a=mp.mpf(aa);b=mp.mpf(bb)
        H=lambda x:quantities(a,b,x)[2]
        end=1/a
        for _ in range(100):
            if H(end)<0:break
            end*=2
        else:raise AssertionError('curvature bracket failed')
        t=bisect(H,mp.mpf(0),end)
        q=bisect(lambda x:quantities(a,b,x)[7],mp.mpf(0),t)
        p=bisect(lambda x:quantities(a,b,x)[8],q,t)
        check('ordered inflection and two peaks',0<q<p<t)
        for fraction in [mp.mpf(j)/20 for j in range(1,20)]:
            x=fraction*t
            y,u,hh,J,K,E,F,Fp,Ep=quantities(a,b,x)
            check('actual inverse equation',abs(y+logcosh(b*y)-x-logcosh(a*x))<mp.mpf('1e-55')*(1+x))
            check('transport and elasticity inequalities',x<y<(1+a)/(1+b)*x and u>1 and E>1)
            check('positive curvature log-concavity',hh>0 and hh*K-J*J<0)
            check('auxiliary derivative signs',(Fp>0)==(x<q))
            check('elasticity derivative signs',(Ep>0)==(x<p))
        for BB in ['1.01','2','20']:
            B=mp.mpf(BB)
            E=lambda x:quantities(a,b,x)[5]
            L=lambda x:E(x)/E(B*x)-1
            R=lambda x:transport(a,b,x)/transport(a,b,B*x)
            c=bisect(L,p/B,p)
            check('crossing lies between dilated peak bounds',p/B<c<p)
            check('LHS strict signs',L(c/2)<0 and L(c*2)>0)
            minval=R(c)
            check('strict ratio endpoint bound',0<minval<1/B)
            level=(minval+1/B)/2
            left=c/2
            while R(left)<level:left/=2
            right=c*2
            while R(right)<level:right*=2
            root1=bisect(lambda x:R(x)-level,left,c)
            root2=bisect(lambda x:R(x)-level,c,right)
            check('two monotone branch roots',0<root1<c<root2)
            check('two branch root residuals',abs(R(root1)-level)<mp.mpf('1e-40') and abs(R(root2)-level)<mp.mpf('1e-40'))
            summaries.append({'a':aa,'b':bb,'B':BB,'critical_x':mp.nstr(c,16),'ratio_minimum':mp.nstr(minval,16)})
    return summaries


def source_checks():
    lib=BASE/'lean/RatioCrossings';pal=BASE/'lean/palomar/RatioCrossings'
    for path in [*lib.glob('*.lean'),pal/'Solution.lean']:
        clean=re.sub(r'/\-.*?\-/', '',path.read_text(),flags=re.S)
        clean=re.sub(r'--[^\n]*','',clean)
        check('proof-bearing files contain no holes or new axioms',not re.search(r'\b(sorry|admit|axiom)\b',clean))
    def block(path):return path.read_text().split('-- BEGIN SHARED DEFINITIONS\n')[1].split('-- END SHARED DEFINITIONS')[0]
    check('independent canonical definitions match',block(lib/'Defs.lean')==block(pal/'Challenge.lean'))
    ch=(pal/'Challenge.lean').read_text();sol=(pal/'Solution.lean').read_text()
    check('Challenge imports only Mathlib',re.findall(r'^import (.*)$',ch,re.M)==['Mathlib'])
    conf=json.loads((pal/'comparator.json').read_text())
    for qualified in conf['theorem_names']:
        name=qualified.rsplit('.',1)[1]
        def typ(text):return re.sub(r'\s+',' ',text.split('theorem '+name,1)[1].split(' := by',1)[0]).strip()
        check('Challenge/Solution theorem signatures match',typ(ch)==typ(sol))
        check('Solution points to matching library theorem','exact RatioCrossings.'+name in sol)
    check('pinned Mathlib revision','31ce06eaadf4a200c0e1407c5f10953cf606b8f8' in (BASE/'lean/lakefile.toml').read_text())


if __name__=='__main__':
    symbolic()
    summaries=numerical()
    source_checks()
    print(json.dumps({'status':'PASS','symbolic':'exact rational-function identities',
        'numerical_precision_decimal_digits':mp.mp.dps,'lean_compiled':False,'comparator_run':False,
        'checks':counts,'total_checks':sum(counts.values()),'illustrations':summaries},indent=2))
