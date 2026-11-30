#!/usr/bin/env python3
"""Independent symbolic, certified-rational, and pinned-code checks; never runs Lean."""
from fractions import Fraction as F
from pathlib import Path
import ast
import hashlib
import itertools
import json
import math
import types

import numpy as np
import sympy as S

from msc_moments import verify_moments

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT/'checks/upstream/castles_quartets.py'
GIT_BLOB = '851d2b07bc1f8cfbad8b0ffe6eb05311a046bef3'


class Interval:
    """Closed exact-rational intervals, including certified radical enclosures."""
    def __init__(self, lo, hi=None):
        self.lo, self.hi = F(lo), F(lo if hi is None else hi)
        assert self.lo <= self.hi
    @staticmethod
    def coerce(v):
        return v if isinstance(v, Interval) else Interval(v)
    def __add__(self, v):
        v=self.coerce(v); return Interval(self.lo+v.lo,self.hi+v.hi)
    __radd__=__add__
    def __neg__(self): return Interval(-self.hi,-self.lo)
    def __sub__(self,v): return self+-self.coerce(v)
    def __rsub__(self,v): return self.coerce(v)+-self
    def __mul__(self,v):
        v=self.coerce(v); p=[a*b for a in (self.lo,self.hi) for b in (v.lo,v.hi)]
        return Interval(min(p),max(p))
    __rmul__=__mul__
    def __truediv__(self,v):
        v=self.coerce(v); assert not v.lo<=0<=v.hi
        return self*Interval(1/v.hi,1/v.lo)
    def __rtruediv__(self,v): return self.coerce(v)/self
    def sqrt(self):
        assert self.lo>=0
        scale=10**35
        def lower(x): return F(math.isqrt(x.numerator*scale*scale//x.denominator),scale)
        return Interval(lower(self.lo),lower(self.hi)+F(1,scale))
    def sign(self): return 1 if self.lo>0 else -1 if self.hi<0 else 0
    def contains(self,v): return self.lo<=v<=self.hi


def log_two_interval(terms=45):
    lo=2*sum((F(1,(2*k+1)*3**(2*k+1)) for k in range(terms)),F(0))
    tail=F(9,4*(2*terms+1)*3**(2*terms+1))
    out=Interval(lo,lo+tail)
    assert out.lo>F(2,3) and out.hi<1
    return out


def symbolic_checks():
    s,t,x,y,a,b,c,f,lam=S.symbols('s t x y a b c f lam',positive=True)
    q=x*y; D=3-2*q; J=a*s+b*t; K=a*(s-1+x)+b*(t-1+y); R=(1-x)*(1-y)
    U=K+c*R; delta=3*U/D; Q=U*(3*J+c)-D*J**2
    # The square-root equation gives the exact bias factorization.
    assert S.factor(Q-D*(f-J)*(f+J-delta)+D*(f*f-delta*f-c*delta/3))==0
    A=J*(D*J-3*K); B=c*(K+3*J*R); C=c*c*R
    assert S.factor(Q.subs({a:lam*a,b:lam*b},simultaneous=True)-(-A*lam**2+B*lam+C))==0
    assert S.factor(D*J-3*K-a*(3*(1-x)-2*q*s)-b*(3*(1-y)-2*q*t))==0
    assert S.factor(Q.subs({a:c,b:c})-c*c*(2*(s+t)+1)*(q*(s+t+1)-1))==0
    k=S.symbols('k',real=True)
    left=(a-k)*(1-x)+(c-k)*(x-q/3)
    right=(b-k)*(1-y)+(c-k)*(y-q/3)
    weighted=s*(a-k)+t*(b-k)
    coef=s*(x-q/3)*(1-y)+t*(y-q/3)*(1-x)
    assert S.factor(s*(1-y)*left+t*(1-x)*right-(1-x)*(1-y)*weighted-(c-k)*coef)==0
    delta_a=(-3*a*(s-1+x)+c*(3*x-q-2))/D
    n_a=S.symbols('ell',real=True)+a*s+2*c/3
    code_a=n_a-(3-q)*f/(3*(s+t))+D*delta_a/3
    bias_a=a*(1-x)+c*(x-q/3)-(1-q/3)*f/(s+t)
    assert S.factor(code_a-S.symbols('ell',real=True)-bias_a)==0
    return 6


def source_nodes():
    raw=SOURCE.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==GIT_BLOB
    module=ast.parse(raw)
    fn=next(n for n in module.body if isinstance(n,ast.FunctionDef) and n.name=='castles')
    names={'p_est','d_est','delta','l_taylor_33','l_est','mu1_est'}
    selected=[]
    for node in fn.body:
        if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id in names for t in node.targets):
            selected.append(node)
        elif isinstance(node,ast.If) and isinstance(node.test,ast.Name) and node.test.id=='balanced':
            selected.append(node)
    assert len(selected)==7
    # This evaluates only the inspected scalar block: no tree I/O or imports.
    return selected


def replay_code(stats):
    env={'np':np,'balanced':True,**stats}
    exec(compile(ast.fix_missing_locations(ast.Module(body=source_nodes(),type_ignores=[])),
                 '<pinned CASTLES scalar block>','exec'),env)
    return [env['l_est'],env['l_a_est'],env['l_b_est'],env['l_c_est'],env['l_d_est']]


def source_symbolic_checks():
    class RationalConstants(ast.NodeTransformer):
        def visit_Constant(self,node):
            if isinstance(node.value,(int,float)) and not isinstance(node.value,bool):
                return ast.Call(func=ast.Name(id='R',ctx=ast.Load()),args=[ast.Constant(str(node.value))],keywords=[])
            return node
    # Real-arithmetic interpretation of the identical AST, with rational literals.
    c,dlt,depth,P,N,da=S.symbols('c delta depth P N da',positive=True)
    names={'delta','l_taylor_33','l_est'}
    nodes=[n for n in source_nodes() if isinstance(n,ast.Assign) and any(
        isinstance(t,ast.Name) and t.id in names for t in n.targets)]
    mod=RationalConstants().visit(ast.Module(body=nodes,type_ignores=[]))
    env={'R':S.Rational,'np':types.SimpleNamespace(sqrt=S.sqrt), 'lm_i':c+dlt,'ln_i':c}
    exec(compile(ast.fix_missing_locations(mod),'<rational pinned internal>','exec'),env)
    expected=(dlt+S.sqrt(dlt*dlt+4*c*dlt/3))/2
    assert S.simplify(env['l_est']-expected)==0
    balanced=next(n for n in source_nodes() if isinstance(n,ast.If))
    mod=RationalConstants().visit(ast.Module(body=balanced.body,type_ignores=[]))
    f=S.symbols('F',positive=True)
    env={'R':S.Rational,'mu1_est':f/depth,'p_est':P}
    for e in 'abcd':env['ln_'+e]=N;env['lm_'+e]=N+da
    exec(compile(ast.fix_missing_locations(mod),'<rational pinned terminals>','exec'),env)
    for e in 'abcd':
        assert S.factor(env['l_'+e+'_est']-(N-(2+P)*f/(3*depth)+(1+2*P)*da/3))==0
    return 5


def interval_point(k,l,a,b,c,lam=1):
    L=log_two_interval(); s=k*L;t=l*L
    x,y=F(1,2**k),F(1,2**l); q=x*y;D=3-2*q
    a,b=Interval.coerce(lam)*a,Interval.coerce(lam)*b
    J=a*s+b*t;K=a*(s-1+x)+b*(t-1+y);R=(1-x)*(1-y)
    delta=3*(K+c*R)/D
    Fhat=(delta+(delta*delta+4*c*delta/3).sqrt())/2
    Q=(K+c*R)*(3*J+c)-D*J*J
    left=a*(1-x)+c*(x-q/3)-(1-q/3)*Fhat/(s+t)
    right=b*(1-y)+c*(y-q/3)-(1-q/3)*Fhat/(s+t)
    return J,K,Interval(R),delta,Fhat,Q,left,right


def certified_grid():
    points=thresholds=sides=0
    rates=(F(1,10),F(1),F(10))
    for k,l,a,b,c in itertools.product(range(1,7),range(1,7),rates,rates,rates):
        J,K,R,delta,Fhat,Q,left,right=interval_point(k,l,a,b,c)
        assert delta.lo>0
        assert (Fhat-delta).lo>0 and (delta+c/3-Fhat).lo>0
        assert Q.sign()==(Fhat-J).sign()!=0
        assert any(v.sign()!=0 for v in (Fhat-J,left,right))
        points+=1
        D=3-2*F(1,2**(k+l))
        A=J*(D*J-3*K);B=c*(K+3*J*R);C=c*c*R
        assert A.lo>0 and B.lo>0 and C.lo>0
        root=(B+(B*B+4*A*C).sqrt())/(2*A)
        on=interval_point(k,l,a,b,c,root)
        assert (on[4]-on[0]).contains(0)
        assert on[6].sign()!=0 or on[7].sign()!=0
        thresholds+=1
        for factor,expected in ((F(1,2),1),(F(2),-1)):
            out=interval_point(k,l,a,b,c,root*factor)
            assert out[5].sign()==expected and (out[4]-out[0]).sign()==expected
            sides+=1
    under=interval_point(1,1,F(10),F(10),F(1))
    over=interval_point(1,1,F(1,10),F(1,10),F(1))
    assert (under[0]-under[4]).lo>F(221,30)
    assert (over[4]-over[0]).lo>F(9,50)
    return points,thresholds,sides


def numerical_upstream_replays():
    count=0
    rates=(.1,1.,10.)
    for k,l,a,b,c in itertools.product(range(1,7),range(1,7),rates,rates,rates):
        s,t=k*math.log(2),l*math.log(2);x,y=2.**(-k),2.**(-l);q=x*y;D=3-2*q
        n=30*2**(k+l);non=20;match=n-non
        K=a*(s-1+x)+b*(t-1+y);R=(1-x)*(1-y)
        delta=3*(K+c*R)/D;Fhat=(delta+math.sqrt(delta*delta+4*c*delta/3))/2
        ds=[(-3*a*(s-1+x)+c*(3*x-q-2))/D]*2+[
            (-3*b*(t-1+y)+c*(3*y-q-2))/D]*2
        ns=[30+a*s+2*c/3]*2+[30+b*t+2*c/3]*2
        stats={'num_m_gts':match,'num_n_gts':non,'lm_i':c+delta,'ln_i':c}
        for e,ni,di in zip('abcd',ns,ds):stats['ln_'+e]=ni;stats['lm_'+e]=ni+di
        observed=replay_code(stats)
        p=(match-(1+non)/2)/(n+1);d=-math.log(1-p)
        expected=[Fhat]+[ni-(2+p)*Fhat/(3*d)+(1+2*p)*di/3 for ni,di in zip(ns,ds)]
        assert max(abs(u-v) for u,v in zip(observed,expected))<2e-11
        count+=1
    return count


def main():
    result={'status':'passed',**verify_moments()}
    result['symbolic_bias_identities']=symbolic_checks()
    result['pinned_code_symbolic_expressions']=source_symbolic_checks()
    points,thresholds,sides=certified_grid()
    result.update(certified_positive_parameter_points=points,
                  certified_zero_internal_bias_thresholds=thresholds,
                  certified_threshold_side_checks=sides,
                  floating_point_pinned_code_replays=numerical_upstream_replays())
    result['upstream_git_blob']=GIT_BLOB
    result['lean_compiled']=False
    from population import population
    result['witnesses']={str(r):population(math.log(2),math.log(2),r,r,1) for r in (.1,10.)}
    (ROOT/'checks/results.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':main()
