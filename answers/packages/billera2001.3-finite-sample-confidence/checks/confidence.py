#!/usr/bin/env python3
"""Finite-sample honest BHV mean confidence set on a prescribed multipartite split universe.

The input must supply an A PRIORI universe of allowed clades and a valid known
population radial cap for EACH conflict component. The caps CANNOT be estimated
from sample maxima without a separate statistical guarantee.

All arithmetic in topology tests is exact SymPy real-algebraic arithmetic.
If a strict comparison cannot be established symbolically, do not certify it.
The confidence squared radius is rational; no floating approximation occurs.
"""
from __future__ import annotations
from collections import deque
from fractions import Fraction as Q
from math import isqrt
from itertools import combinations
import json,sys
import sympy as sp


def canonical_clade(x,taxa):
    clade=frozenset(map(int,x));taxa=set(taxa)
    if not clade.issubset(taxa) or len(clade)<2 or len(clade)>=len(taxa):
        raise ValueError('rooted nontrivial clade must have size 2..number of taxa-1')
    return tuple(sorted(clade))


def compatible(a,b):
    a,b=set(a),set(b)
    return a.issubset(b) or b.issubset(a) or a.isdisjoint(b)


def conflict_components(clades):
    n=len(clades)
    adj=[set() for _ in clades]
    for i,j in combinations(range(n),2):
        if not compatible(clades[i],clades[j]):adj[i].add(j);adj[j].add(i)
    remaining=set(range(n));components=[]
    while remaining:
        seed=min(remaining);q=[seed];remaining.remove(seed);c=[]
        while q:
            a=q.pop();c.append(a)
            for b in sorted(adj[a]&remaining):remaining.remove(b);q.append(b)
        comp=set(c);parts=[];unseen=set(c)
        while unseen:
            seed=min(unseen)
            part={seed};queue=[seed];unseen.remove(seed)
            while queue:
                u=queue.pop()
                for v in sorted((comp-adj[u]-{u})&unseen):
                    unseen.remove(v);part.add(v);queue.append(v)
            parts.append(tuple(sorted(part)))
        for part in parts:
            for i,j in combinations(part,2):
                if j in adj[i]:
                    raise ValueError('universe conflict component is not complete multipartite '
                                     '(incompatible clades inside a proposed independent part): '
                                     +str((clades[i],clades[j])))
        for pa,pb in combinations(parts,2):
            for i in pa:
                for j in pb:
                    if j not in adj[i]:raise ValueError('universe is not complete multipartite')
        components.append(tuple(parts))
    return tuple(components)


def to_sympy(q:Q):return sp.Rational(q.numerator,q.denominator)
def to_fraction(x):
    if isinstance(x,bool): raise ValueError('expected nonnegative rational, not bool')
    return Q(str(x))
def ceil_sqrt(x:int)->int:
    if x<0:raise ValueError('negative square root')
    r=isqrt(x)
    return r if r*r==x else r+1

def get_confidence_integer(total_parts:int,delta:Q):
    if not Q(0)<delta<Q(1):raise ValueError('failure_probability must be in (0,1)')
    k=0
    while (2**k)*delta<3*total_parts:k+=1
    return k

def sign_exact(x):
    x=sp.simplify(x)
    if x.is_positive is True:return 1
    if x.is_negative is True:return -1
    if x.is_zero is True:return 0
    z=x.equals(0)
    if z is True:return 0
    # Never convert an inconclusive numerical approximation into a theorem.

    return None


def strict_margin_positive(norm_sq, beta, epsilon):
    """Compare sqrt(nonnegative rational)-beta > epsilon exactly when beta rational."""
    b=sp.simplify(beta+epsilon)
    if b.is_nonnegative is True and norm_sq.is_Rational and b.is_Rational:
        return norm_sq > b*b
    return sign_exact(sp.sqrt(norm_sq)-b)==1


def strict_margin_negative(norm_sq,beta,epsilon):
    """Compare sqrt(norm_sq)-beta < -epsilon (safely if comparison undecidable)."""
    b=sp.simplify(beta-epsilon)
    if b.is_positive is True and norm_sq.is_Rational and b.is_Rational:
        return norm_sq < b*b
    return sign_exact(b-sp.sqrt(norm_sq))==1


def evaluate(data):
    taxa=tuple(sorted(set(int(x) for x in data['taxa'])))
    if len(taxa)<3:raise ValueError('need at least 3 leaves')
    clades=tuple(sorted({canonical_clade(c,taxa) for c in data['allowed_clades']},
                        key=lambda x:(len(x),x)))
    if not clades:raise ValueError('nonempty a priori clade universe required')
    if len(clades)!=len(data['allowed_clades']):raise ValueError('duplicate allowed clades')
    groups=conflict_components(clades)
    n=len(data['trees']);
    if n<1:raise ValueError('need at least one iid observation')
    sigma={s:i for i,s in enumerate(clades)}
    observed=[]
    for t in data['trees']:
        vals=[Q(0)]*len(clades); seen=set()
        for e in t.get('splits',[]):
            c=canonical_clade(e['clade'],taxa)
            if c not in sigma:raise ValueError('observed clade outside a priori universe')
            if c in seen:raise ValueError('duplicate clade in observed tree')
            seen.add(c); v=to_fraction(e['length'])
            if v<0:raise ValueError('negative BHV length')
            vals[sigma[c]]=v
        for i,j in combinations(range(len(clades)),2):
            if vals[i]>0 and vals[j]>0 and not compatible(clades[i],clades[j]):
                raise ValueError('input tree contains incompatible positive clades')
        observed.append(vals)
    caps=[to_fraction(x) for x in data['known_population_radial_bounds']]
    if len(caps)!=len(groups) or any(c<=0 for c in caps):
        raise ValueError('supply one known strictly positive population radial cap per component')
    delta=to_fraction(data['failure_probability']);M=sum(map(len,groups))
    k=get_confidence_integer(M,delta)
    sqrt_n=ceil_sqrt(n);sqrt_kn=ceil_sqrt(k*n);sqrt_2kn=ceil_sqrt(2*k*n)
    out=[];radius_sq=Q(0)
    for j,(pages,R) in enumerate(zip(groups,caps)):
        u_bound=R*Q(sqrt_n+sqrt_kn,n)
        b_bound=R*Q(sqrt_2kn,2*n)
        eps=u_bound+b_bound
        # In singleton-ray components use direct signed margin and Hoeffding.
        scalar_component=all(len(page)==1 for page in pages)
        if scalar_component:
            eps=R*Q(sqrt_2kn,n)
            u_bound=Q(0)  # scalar signed-contrast bound; no separate vector event
            b_bound=Q(0)
        radius_sq+=4*eps**2
        observed_total=[]
        page_sums=[]
        page_norm_means=[]
        for page in pages:
            vec=[sum((row[s] for row in observed),Q(0))/n for s in page]
            v=[to_sympy(x) for x in vec]
            r2=sp.simplify(sum((x*x for x in v),sp.Integer(0)))
            norms=[sp.sqrt(sum((to_sympy(row[s])**2 for s in page),sp.Integer(0)))
                   for row in observed]
            page_sums.append((vec,r2))
            page_norm_means.append(sp.simplify(sum(norms)/n))
        tot=sp.simplify(sum(page_norm_means))
        margins=[];winner=[];strong=[];origin_possible=True
        for p,((vec,r2),vlength) in enumerate(zip(page_sums,page_norm_means)):
            beta=sp.simplify(tot-vlength)
            margin=sp.simplify(sp.sqrt(r2)-beta)
            margins.append((margin,r2,beta,vec))
            exact_sign=sign_exact(margin)
            if exact_sign is None:raise ValueError('unresolved exact radical sign for empirical mean: '+str(margin))
            if exact_sign==1:winner.append(p)
            if strict_margin_positive(r2,beta,to_sympy(eps)):
                strong.append(p)
            if not strict_margin_negative(r2,beta,to_sympy(eps)):
                origin_possible=False
        if len(winner)>1:raise AssertionError('two positive page margins (invalid input)')
        if len(strong)>1:raise AssertionError('two statistically certified page margins')
        selected=winner[0] if winner else None
        observed_norms=[]
        for row in observed:
            v=sp.sqrt(sum((to_sympy(row[s])**2 for page in pages for s in page),sp.Integer(0)))
            verdict=sign_exact(v-to_sympy(R))
            if verdict is None:
                raise ValueError('radical cap comparison could not be certified')
            if verdict==1:
                raise ValueError(f'observation {len(observed_norms)} violates known radial cap for component {j}')
            observed_norms.append(v)
        o={'component':j,'pages':[[list(clades[s]) for s in p] for p in pages],
           'known_population_radial_cap':str(R),'vector_tolerance':str(u_bound) if not scalar_component else None,
           'outside_mass_tolerance':str(b_bound) if not scalar_component else None, 'margin_tolerance':str(eps),
           'selected_empirical_page':selected,
           'certified_population_page':strong[0] if strong else None,
           'certified_population_origin':bool(origin_possible),
           'margin_descriptors':[], 'empirical_mean':[]}
        for p,(margin,r2,beta,vec) in enumerate(margins):
            o['margin_descriptors'].append({'page':p,'vector_norm_squared':str(r2),
                 'outside_radial_mean':str(beta),'margin_exact':str(margin),
                 'positive_lower_bound_certified':p in strong})
        if selected is not None:
            margin,r2,beta,vec=margins[selected]
            for s,val in zip(pages[selected],vec):
                length=sp.simplify(margin*to_sympy(val)/sp.sqrt(r2))
                if sign_exact(length)==1:
                    o['empirical_mean'].append({'clade':list(clades[s]),'length_exact':str(length),
                        'positive_population_split_certified':selected in strong and (scalar_component or val>u_bound)})
        out.append(o)
    return {'status':'valid exact-statistics certificate conditional on stated population support and caps',
      'taxa':list(taxa),'observations':n,'allowed_clades':[list(s) for s in clades],
      'known_support_required':True,'population_caps_not_sample_estimates':True,
      'independent_identically_distributed_required':True,
      'failure_probability':str(delta),'number_of_pages':M,
      'confidence_integer':k,'confidence_integer_certificate':f'3*{M}*2^(-{k}) <= {delta}',
      'confidence_radius_squared':str(radius_sq),
      'claim':'P(d_BHV(empirical_mean,population_mean)^2 <= confidence_radius_squared) >= 1-failure_probability',
      'components':out,
      'comparison_note':'Uncertified radical signs are never accepted as positive/negative evidence; unresolved signs are conservative.'}


def main():
    if sys.argv[1:]==['--demo']:
        import pathlib
        path=pathlib.Path(__file__).with_name('demo.json')
        d=json.loads(path.read_text())
    else:d=json.load(sys.stdin)
    print(json.dumps(evaluate(d),indent=2))

if __name__=='__main__':main()
