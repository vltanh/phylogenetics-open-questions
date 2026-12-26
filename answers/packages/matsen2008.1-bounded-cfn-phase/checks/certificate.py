#!/usr/bin/env python3
"""Exact bounded-CFN three-topology overlap certificates (standard library only)."""
from fractions import Fraction as F
from itertools import product
import argparse,json

SIGNS=tuple(product((-1,1),repeat=4))
PAIR_INDEX=((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))
PERM=((0,1,2,3,4,5,6,7),(0,2,1,3,4,6,5,7),(0,3,2,1,6,5,4,7))
LEAF_PERM=((0,1,2,3),(0,2,1,3),(0,3,2,1))
BALANCED={5,6,9,10}

def relabel(q,T): return tuple(q[j] for j in PERM[T])

def endpoints(a,b,c):
    return tuple(tuple(a if s<0 else b for s in ss)+(c,) for ss in SIGNS)

def fourier(p,T=0):
    x,y,z,w,t=p
    return relabel((F(1),x*y,t*x*z,t*x*w,t*y*z,t*y*w,z*w,x*y*z*w),T)

def mixture(weights,components,T):
    return tuple(sum(w*fourier(p,T)[j] for w,p in zip(weights,components)) for j in range(8))

def inverse(q,s):
    return (q[0]+sum(q[j+1]*s[u]*s[v] for j,(u,v) in enumerate(PAIR_INDEX))+
            q[7]*s[0]*s[1]*s[2]*s[3])/16

def pruning(p,s,T=0):
    x,y,z,w,t=p
    s1,s2,s3,s4=(s[j] for j in LEAF_PERM[T])
    def edge(f,u,v):return (1+f*u*v)/2
    return sum(F(1,2)*edge(x,u,s1)*edge(y,u,s2)*edge(t,u,v)*edge(z,v,s3)*edge(w,v,s4)
               for u,v in product((-1,1),repeat=2))

def parameters(a,b,lo,c):
    if not (0<a<b<1 and 0<lo<=c<1):raise ValueError('Require 0<a<b<1 and 0<lo<=c<1.')
    d=(a+b)/2;e=(b-a)/2
    threshold=4*a*b/(a+b)**2
    uniform=(c*(a+b)**2-4*a*b)/(b-a)**2
    K=(1+(d*d+e*e)*(2+4/c))/e**4
    return d,e,threshold,uniform,K

def inward_step(a,b,lo,c):
    parameters(a,b,lo,c)
    if not (lo<c and 4*a*b<c*(a+b)**2):
        raise ValueError("Inward construction requires lo<c and a strict overlap gap.")
    return min((b-a)/4,(c-lo)/2,(c*(a+b)**2-4*a*b)/(2*((a+b)**2+4*(b-a))))

def certificate(a,b,lo,c,h=None):
    d,e,threshold,r,K=parameters(a,b,lo,c)
    if c<threshold:return dict(status='empty',threshold=threshold,separation_slack=4*a*b-c*(a+b)**2)
    components=endpoints(a,b,c)
    base=tuple((r+(4*(1-r) if i in BALANCED else 0))/16 for i in range(16))
    q=(F(1),)+(c*d*d,)*6+(r*d**4+(1-r)*(a*b)**2,)
    h=tuple(F(0) for _ in range(8)) if h is None else tuple(map(F,h))
    if len(h)!=8 or h[0]:raise ValueError('Perturbation has eight coordinates and h[0]=0.')
    allweights=[];budgets=[]
    for T in range(3):
        hh=relabel(h,T)
        al=tuple(hh[j]/(e*e*(1 if j in (1,6) else c)) for j in range(1,7))
        be=(hh[7]-d*d*e*e*sum(al))/e**4
        budget=sum(map(abs,al))+abs(be)
        wi=tuple(base[i]+(sum(al[j]*ss[u]*ss[v] for j,(u,v) in enumerate(PAIR_INDEX))+
                          be*ss[0]*ss[1]*ss[2]*ss[3])/16 for i,ss in enumerate(SIGNS))
        if min(wi)<0:raise ValueError('Perturbation produces a negative component weight.')
        assert sum(wi)==1
        assert mixture(wi,components,T)==tuple(x+y for x,y in zip(q,h))
        allweights.append(wi);budgets.append(budget)
    observed=tuple(inverse(tuple(x+y for x,y in zip(q,h)),s) for s in SIGNS)
    assert min(observed)>0 and sum(observed)==1
    return dict(status='boundary' if c==threshold else 'interior',threshold=threshold,
                uniform_share=r,cube_constant=K,certified_closed_cube_radius=r/(2*K),
                fourier=tuple(x+y for x,y in zip(q,h)),pattern_probabilities=observed,
                components=components,weights_by_topology=allweights,budgets=budgets,
                exact=True)

def stringify(x):
    if isinstance(x,F):return str(x)
    if isinstance(x,dict):return {k:stringify(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)):return [stringify(v) for v in x]
    return x

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--a',default='1/5');p.add_argument('--b',default='4/5')
    p.add_argument('--lo',default='1/5');p.add_argument('--c',default='4/5')
    p.add_argument('--inward',action='store_true',help='Move every component fidelity strictly inside the supplied band.')
    p.add_argument('--perturb',default=None,help='Eight comma-separated rational Fourier perturbations; first is zero.')
    args=p.parse_args()
    h=None if args.perturb is None else args.perturb.split(',')
    try:
        aa,bb,ll,cc=map(F,(args.a,args.b,args.lo,args.c))
        if args.inward:
            step=inward_step(aa,bb,ll,cc)
            r=certificate(aa+step,bb-step,ll,cc-step,h=h)
            r['inward_step']=step
            r['original_band']=(aa,bb,ll,cc)
        else:r=certificate(aa,bb,ll,cc,h=h)
    except ValueError as e:p.error(str(e))
    print(json.dumps(stringify(r),indent=2))

if __name__=='__main__':main()
