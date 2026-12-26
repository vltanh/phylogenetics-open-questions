#!/usr/bin/env python3
"""Exact free-endpoint PCA in R x Spider_k, k >= 2.

Rational input. The exact mode uses rational polynomial arithmetic, real-root
isolation and algebraic-value comparisons, never an optimizer's local stopping
rule. --numeric uses the same candidate equations with floating roots and is
explicitly not an exact certificate.
"""
from __future__ import annotations
import argparse
from dataclasses import dataclass
from functools import cmp_to_key, lru_cache
from itertools import combinations, permutations, product
import json
from pathlib import Path
import numpy as np
import sympy as sp

S=sp.Symbol('s')
Z=sp.Symbol('z')
Q=sp.Rational


@dataclass(frozen=True)
class Datum:
    x: sp.Rational
    y: sp.Rational
    page: int
    w: sp.Rational


def read_data(raw):
    def page_number(value):
        if type(value) not in (int, str):
            raise ValueError("page identifiers must be integers")
        return int(value)

    rows = [
        Datum(Q(str(point["x"])), Q(str(point["y"])), page_number(point["page"]),
              Q(str(point.get("weight", 1))))
        for point in raw["points"]
    ]
    inferred_pages = sorted({point.page for point in rows})
    labels = tuple(dict.fromkeys(page_number(p) for p in raw.get("pages", inferred_pages)))
    if len(labels) < 2:
        raise ValueError("at least two pages must be declared")
    if any(point.y < 0 or point.w < 0 or point.page not in labels for point in rows):
        raise ValueError("heights and weights must be nonnegative and pages declared")
    return rows, labels


def poly(expr):
    return sp.Poly(expr,S,domain=sp.QQ)


def root_interval(r):
    if isinstance(r,sp.Rational):return r,r
    c,base=r.as_coeff_Mul()
    iv=base._get_interval()
    values=(Q(c)*Q(iv.a),Q(c)*Q(iv.b))
    return min(values),max(values)


def refine(r):
    if not isinstance(r,sp.Rational):
        _,base=r.as_coeff_Mul()
        base._set_interval(base._get_interval().refine())


def imul(a,b):
    v=[x*y for x in a for y in b]
    return min(v),max(v)


def ipoly(p,iv):
    out=(Q(0),Q(0))
    for c in p.all_coeffs():
        out=imul(out,iv)
        out=(out[0]+c,out[1]+c)
    return out


@lru_cache(maxsize=None)
def root_poly(r):
    if isinstance(r,sp.Rational):return poly(S-r)
    c,base=r.as_coeff_Mul()
    return poly(base.poly.as_expr().subs(base.poly.gen,S/c)).monic()


def sign_at(p,r):
    p=poly(p)
    if p.is_zero:return 0
    if isinstance(r,sp.Rational):return int(sp.sign(p.eval(r)))
    rp=root_poly(r)
    if p.rem(rp).is_zero:return 0
    common=sp.gcd(p,rp)
    while True:
        iv=root_interval(r)
        if common.degree()>0 and common.count_roots(*iv)==1:return 0
        lo,hi=ipoly(p,iv)
        if lo>0:return 1
        if hi<0:return -1
        refine(r)


def compare(a,b):
    if a==b:return 0
    if isinstance(a,sp.Rational) and isinstance(b,sp.Rational):return 1 if a>b else -1
    common=sp.gcd(root_poly(a),root_poly(b))
    while True:
        aa,ab=root_interval(a);ba,bb=root_interval(b)
        if ab<ba:return -1
        if bb<aa:return 1
        if common.degree()>0 and common.count_roots(max(aa,ba),min(ab,bb))==1:return 0
        refine(a);refine(b)


def unique_algebraic(values):
    out=[]
    for value in sorted(values,key=cmp_to_key(compare)):
        if not out or compare(out[-1],value)!=0:out.append(value)
    return out


def real_roots(expr):
    p=poly(expr)
    if p.is_zero or p.degree()<=0:return []
    return unique_algebraic(sp.polys.polytools.real_roots(p,radicals=False))


def rational_function(expr):
    num,den=sp.fraction(sp.cancel(expr))
    return poly(num),poly(den)


def algebraic_value(expr,r):
    """Canonical real root for a rational function at a real algebraic root."""
    num,den=rational_function(expr)
    if isinstance(r,sp.Rational):
        if den.eval(r)==0:raise ZeroDivisionError
        return Q(num.eval(r)/den.eval(r))
    if sign_at(den, r) == 0:
        raise ZeroDivisionError("pole at the selected algebraic root")
    rp=root_poly(r)
    result=sp.resultant(rp.as_expr(),den.as_expr()*Z-num.as_expr(),S)
    if result==0:raise ArithmeticError('undefined algebraic substitution')
    candidates=unique_algebraic(sp.polys.polytools.real_roots(sp.Poly(result,Z),radicals=False))
    while True:
        iv=root_interval(r);ni=ipoly(num,iv);di=ipoly(den,iv)
        if di[0]<=0<=di[1]:
            refine(r);continue
        fi=imul(ni,(1/di[1],1/di[0]))
        remaining=[]
        for v in candidates:
            vi=root_interval(v)
            if not (vi[1]<fi[0] or fi[1]<vi[0]):remaining.append(v)
        if len(remaining)==1:return remaining[0]
        if not remaining:raise ArithmeticError('resultant value lost from its exact interval')
        refine(r)
        for v in remaining:refine(v)


def between(a,b):
    """A rational strictly between exact ordered roots; b=None means infinity."""
    if b is None:return sp.floor(root_interval(a)[1])+1
    while True:
        au=root_interval(a)[1];bl=root_interval(b)[0]
        if au<bl:return Q(au+bl)/2
        refine(a);refine(b)


def regimes(rows,j,k):
    """Enumerate cells by vertical slabs of the rational affine-line arrangement.

Coincident lines are deduplicated. Closures of the full-dimensional cells cover
all boundary/vertex points because adjacent formulas agree there.
"""
    foreign=[i for i,a in enumerate(rows) if a.page not in (j,k)]
    lines=sorted({(rows[i].x,sgn*rows[i].y) for i in foreign for sgn in (-1,1)})
    events={Q(0)}
    for (a,b),(c,d) in combinations(lines,2):
        if b!=d:
            t=(c-a)/(b-d)
            if t>0:events.add(t)
    events=sorted(events)
    patterns=set()
    for left,right in zip(events,events[1:]+[None]):
        s=(left+right)/2 if right is not None else left+1
        values=sorted({a+b*s for a,b in lines})
        bs=[Q(0)] if not values else [values[0]-1]+[(a+b)/2 for a,b in zip(values,values[1:])]+[values[-1]+1]
        for b in bs:
            g=[]
            for a in rows:
                if a.page==j:g.append(-1)
                elif a.page==k:g.append(1)
                elif b<a.x-s*a.y:g.append(1)
                elif b>a.x+s*a.y:g.append(-1)
                else:g.append(0)
            patterns.add(tuple(g))
    return sorted(patterns)


def all_regimes(rows,j,k):
    """Transparent finite reference family used by the formal specification."""
    free=[i for i,a in enumerate(rows) if a.page not in (j,k)]
    for sides in product((-1,0,1),repeat=len(free)):
        g=[-1 if a.page==j else 1 if a.page==k else 0 for a in rows]
        for i,v in zip(free,sides):g[i]=v
        yield tuple(g)


def pieces(rows,j,k,g):
    W=sum(a.w for a in rows);W0=sum(a.w for a,t in zip(rows,g) if t==0)
    X=sum(a.w*a.x for a in rows);X0=sum(a.w*a.x for a,t in zip(rows,g) if t==0)
    X2=sum(a.w*a.x**2 for a in rows);X20=sum(a.w*a.x**2 for a,t in zip(rows,g) if t==0)
    Y2=sum(a.w*a.y**2 for a in rows);Y20=sum(a.w*a.y**2 for a,t in zip(rows,g) if t==0)
    V=sum(a.w*t*a.y for a,t in zip(rows,g))
    XV=sum(a.w*t*a.x*a.y for a,t in zip(rows,g))
    A=W0+W*S*S;B=X0+V*S+X*S*S
    C=X20+Y2+2*XV*S+(X2+Y20)*S*S
    lower=[];upper=[]
    for a,t in zip(rows,g):
        if a.page in (j,k):continue
        if t==1:upper.append(a.x-S*a.y)
        elif t==-1:lower.append(a.x+S*a.y)
        else:lower.append(a.x-S*a.y);upper.append(a.x+S*a.y)
    lower=list(dict.fromkeys(lower));upper=list(dict.fromkeys(upper))
    return A,B,C,lower,upper


def branch_list(rows,j,k,g):
    A,B,C,L,U=pieces(rows,j,k,g)
    # Interior branch, then every finite facet. Including extra facet points
    # is harmless; each retained point is a feasible actual crossing line.
    out=[('interior',sp.cancel(B/A),(sp.expand(A*C-B*B),sp.expand(A*(1+S*S))))]
    for b in dict.fromkeys(L+U):
        out.append(('boundary',b,(sp.expand(A*b*b-2*B*b+C),1+S*S)))
    for kind,b,(N,D) in out:
        bnum,bden=rational_function(b)
        # A positive denominator for all s>0 is used to translate feasibility.
        if kind=='interior':
            conditions=[sp.expand(B-A*l) for l in L]+[sp.expand(A*u-B) for u in U]
        else:
            conditions=[sp.expand(b-l) for l in L]+[sp.expand(u-b) for u in U]
        yield {'kind':kind,'b':b,'N':N,'D':D,'conditions':conditions,'pair':(j,k),'regime':g}


def exact_branch_candidates(branch):
    N,D=branch['N'],branch['D']
    H=sp.expand(sp.diff(N,S)*D-N*sp.diff(D,S))
    assert poly(H).degree()<=6 or poly(H).is_zero
    domain_roots=[]
    for p in branch['conditions']:
        domain_roots.extend(r for r in real_roots(p) if compare(r,Q(0))>0)
    domain_roots=unique_algebraic(domain_roots)
    parameters=list(domain_roots)
    parameters.extend(r for r in real_roots(H) if compare(r,Q(0))>0)
    # H=0 makes the objective constant on all s>0. Guard roots cover
    # zero-dimensional feasible sets; rational samples cover open sign cells.
    if poly(H).is_zero:
        ends=[Q(0)]+domain_roots
        parameters.extend(between(a,b) for a,b in zip(ends,domain_roots+[None]))
    for r in dict.fromkeys(parameters):
        if all(sign_at(p,r)>=0 for p in branch['conditions']):
            value=algebraic_value(N/D,r)
            yield dict(branch,s=r,value=value,stationary=H)


def numeric_branch_candidates(branch):
    N,D=branch['N'],branch['D']
    H=sp.expand(sp.diff(N,S)*D-N*sp.diff(D,S))
    parameters=[]
    def roots(p):
        p=poly(p)
        if p.is_zero or p.degree()<=0:return []
        return [r.real for r in np.roots([float(c) for c in p.all_coeffs()]) if abs(r.imag)<1e-7 and r.real>1e-9]
    dr=sorted(set(r for p in branch['conditions'] for r in roots(p)))
    parameters.extend(dr);parameters.extend(roots(H))
    if poly(H).is_zero:
        ends=[0.]+dr
        parameters.extend((a+b)/2 if b is not None else a+1 for a,b in zip(ends,dr+[None]))
    for r in parameters:
        if all(float(poly(p).eval(r))>=-1e-7 for p in branch['conditions']):
            yield dict(branch,s=r,value=float(poly(N).eval(r)/poly(D).eval(r)),stationary=H)


def exceptional(rows,labels):
    W=sum(a.w for a in rows);X=sum(a.w*a.x for a in rows)
    Y2=sum(a.w*a.y*a.y for a in rows)
    for j in labels:
        signed=sum(a.w*a.y*(1 if a.page==j else -1) for a in rows)
        h=max(Q(0),signed/W)
        value=sum(a.w*(a.y-h if a.page==j else a.y+h)**2 for a in rows)
        yield {'kind':'horizontal','page':j,'h':h,'value':value}
    b=X/W
    for j,k in combinations(labels,2):
        value=sum(a.w*((a.x-b)**2+(0 if a.page in (j,k) else a.y*a.y)) for a in rows)
        yield {'kind':'vertical','pair':(j,k),'b':b,'value':value}


def projection_expr(row,candidate):
    if candidate['kind']=='horizontal':return row.x
    if candidate['kind']=='vertical':
        j,k=candidate['pair']
        return row.y if row.page==j else -row.y if row.page==k else Q(0)
    j,k=candidate['pair'];b=candidate['b'];s=candidate['s']
    delta=row.x-b
    if row.page==j:return sp.cancel((delta+S*row.y)/(1+S*S))
    if row.page==k:return sp.cancel((delta-S*row.y)/(1+S*S))
    t=candidate['regime'][candidate['_row_index']]
    return sp.cancel((delta-S*row.y)/(1+S*S)) if t==1 else sp.cancel((delta+S*row.y)/(1+S*S)) if t==-1 else Q(0)


def recover_segment(rows,candidate,exact=True):
    expr=[];values=[]
    for i,a in enumerate(rows):
        c=dict(candidate,_row_index=i)
        p=projection_expr(a,c);expr.append(p)
        values.append(algebraic_value(p,candidate['s']) if exact and candidate['kind'] not in ('horizontal','vertical') else p if exact else float(sp.N(p.subs(S,candidate.get('s',0)) if hasattr(p,'subs') else p)))
    order=sorted(range(len(rows)),key=cmp_to_key(lambda i,j:compare(values[i],values[j]))) if exact else sorted(range(len(rows)),key=lambda i:values[i])
    endpoints=[]
    for i in [order[0],order[-1]]:
        t=expr[i]
        if candidate['kind']=='horizontal':
            endpoints.append({'x':str(t),'y':str(candidate['h']),'page':candidate['page']});continue
        j,k=candidate['pair']
        positive=(compare(values[i],Q(0))>=0) if exact else values[i]>=0
        if candidate['kind']=='vertical':
            endpoints.append({'x':str(candidate['b']),'y':str(abs(t)),'page':j if positive else k});continue
        x=candidate['b']+t;y=S*t if positive else -S*t
        if exact:
            endpoints.append({'x':str(algebraic_value(x,candidate['s'])),'y':str(algebraic_value(y,candidate['s'])),'page':j if positive else k})
        else:
            endpoints.append({'x':float(x.subs(S,candidate['s'])),'y':float(y.subs(S,candidate['s'])),'page':j if positive else k})
    return endpoints


def solve(rows,labels,exact=True,exhaustive=False):
    if sum(a.w for a in rows)==0:
        p={'x':str(rows[0].x),'y':str(rows[0].y),'page':rows[0].page} if rows else {'x':'0','y':'0','page':labels[0]}
        return {'kind':'point','value':Q(0),'endpoints':[p,p],'candidate_count':1,'exact':True}
    best=None;count=0;cellcount=0;branchcount=0
    def update(c):
        nonlocal best,count
        count+=1
        if best is None or (compare(c['value'],best['value'])<0 if exact else float(c['value'])<float(best['value'])-1e-10):best=c
    for c in exceptional(rows,labels):update(c)
    for j,k in permutations(labels,2):
        for g in (all_regimes(rows,j,k) if exhaustive else regimes(rows,j,k)):
            cellcount+=1
            for branch in branch_list(rows,j,k,g):
                branchcount+=1
                for c in (exact_branch_candidates(branch) if exact else numeric_branch_candidates(branch)):update(c)
    best=dict(best)
    best.update(endpoints=recover_segment(rows,best,exact),candidate_count=count,cell_count=cellcount,branch_count=branchcount,exact=exact,enumeration='all_regimes' if exhaustive else 'arrangement_cells')
    return best


def json_result(result):
    out={k:v for k,v in result.items() if k not in ('conditions','regime','stationary','N','D')}
    for key in ['value','s','b','h']:
        if key in out:out[key]=str(out[key])
    if 'value' in result:out['value_approx']=float(sp.N(result['value'],16))
    return out


def algebraic_record(value):
    lo,hi=root_interval(value)
    return {'expression':str(value),'polynomial':str(root_poly(value).as_expr()),'isolating_interval':[str(lo),str(hi)]}


def selected_certificate(result):
    if not result['exact']:raise ValueError('certificates require exact mode')
    out={'scope':'Selected-candidate exact algebraic data; globality follows from complete search and its theorem, not this local record alone.',
         'result':json_result(result),'objective':algebraic_record(result['value'])}
    if result['kind'] in ('interior','boundary'):
        out['slope']=algebraic_record(result['s'])
        out['intercept']=algebraic_record(algebraic_value(result['b'],result['s']))
        out['regime']=list(result['regime'])
        out['numerator']=str(result['N']);out['denominator']=str(result['D'])
        out['stationary_polynomial']=str(result['stationary'])
        out['guards']=[{'polynomial':str(p),'sign':sign_at(p,result['s'])} for p in result['conditions']]
    return out


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path);p.add_argument('--numeric',action='store_true')
    p.add_argument('--exhaustive-regimes',action='store_true',help='use the complete regime family of the formal specification')
    p.add_argument('--certificate',type=Path,help='write the exact selected-candidate algebraic record')
    args=p.parse_args();rows,labels=read_data(json.loads(args.input.read_text(), parse_float=str))
    if args.numeric and args.certificate:p.error('--certificate requires exact mode')
    result=solve(rows,labels,not args.numeric,args.exhaustive_regimes)
    if args.certificate:args.certificate.write_text(json.dumps(selected_certificate(result),indent=2)+'\n')
    print(json.dumps(json_result(result),indent=2))
