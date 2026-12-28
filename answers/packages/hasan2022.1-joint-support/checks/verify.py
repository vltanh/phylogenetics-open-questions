#!/usr/bin/env python3
"""Independent finite nucleotide laws versus exact rational factor covariance."""
from fractions import Fraction as Q
import itertools,json,random
from joint_sampler import FiniteSampler, placement_support, jc_placement, jc_distance, tally, tickets
from pathlib import Path
from joint_sampler import load_model,moments_factor,source_moments,jc,JointSampler,dumpable

rng=random.Random(924107)
counts={'random_source_models':0,'source_state_assignments':0,'jc_triples':0,'mixture_obstructions':0,'streaming_basis_comparisons':0,'global_site_scope_checks':0,'different_size_classes':0}

def stochastic(r):
    v=[rng.randrange(4) for _ in range(r)]
    if not sum(v):v[0]=1
    return [Q(x,sum(v)) for x in v]

def validate(obj):
    m=load_model(dumpable(obj));mass,mean,cov=source_moments(m);fm,fc,F=moments_factor(m)
    assert mass==1 and mean==fm and cov==fc
    assert all(v>=0 for v,col in F)
    counts['source_state_assignments']+=sum(m['r']**len(c['parents']) for c in m['cats'])
    return m,mean,cov,F

for r in [2,3,4]:
    for n in range(2,6):
        for it in range(12):
            par=[None]+[rng.randrange(v) for v in range(1,n)]
            cats=[]
            ws=stochastic(2)
            for w in ws:
                cp=[None]+[rng.randrange(v) for v in range(1,n)]
                cats.append({'weight':w,'root':stochastic(r),'parents':cp,'transitions':[None]+[[stochastic(r) for _ in range(r)] for _ in range(1,n)]})
            refs=list(range(1,n))
            scores=[[[Q(rng.randint(-2,3),rng.randint(1,3)) for b in range(r)] for a in range(r)] for _ in refs]
            validate({'states':r,'parents':par,'references':refs,'classes':cats,'scores':scores})
            counts['random_source_models']+=1

for u,v,w in itertools.product([Q(0),Q(1,4),Q(1,2),Q(3,4),Q(1)],repeat=3):
    obj={'states':4,'parents':[None,0,1,1],'references':[2,3],
         'classes':[{'weight':1,'root':[Q(1,4)]*4,'transitions':[None,jc(u),jc(v),jc(w)]}]}
    m,mean,cov,F=validate(obj)
    assert mean==[Q(3,4)*(1-u*v),Q(3,4)*(1-u*w)]
    assert cov[0][1]==Q(3,16)*v*w*(1-u)*(1+3*u)
    if u*v*w:
        assert cov[0][1]/((u*v)*(u*w))==Q(3,16)*(1/u**2+2/u-3)
    counts['jc_triples']+=1

obj={'states':4,'parents':[None,0,0],'references':[1,2],
     'classes':[{'weight':Q(1,2),'root':[Q(1,4)]*4,'transitions':[None,jc(Q(1,2)),jc(Q(1,3))]},
                {'weight':Q(1,2),'root':[Q(1,4)]*4,'transitions':[None,jc(Q(1,4)),jc(Q(1,9))]}]}
m,mean,cov,F=validate(obj)
assert cov[0][1]==Q(1,128)
counts['mixture_obstructions']+=1
Path(__file__).with_name('example.json').write_text(json.dumps(dumpable(obj),indent=2)+'\n')

# Compare outer products of the responses to standard basis inputs.
class Basis:
    def __init__(self,k):self.k=k;self.j=0
    def gauss(self,mu,sigma):
        y=float(self.j==self.k);self.j+=1;return y
sampler=JointSampler(m)
nnoise=len(sampler.cache)*((len(m['parents'])-1)*m['r']**2+1)
streamcov=[[0.0]*2 for _ in range(2)]
for k in range(nnoise):
    delta=sampler.draw(Basis(k),sites=1,center=[0.,0.])
    for i in range(2):
        for j in range(2):streamcov[i][j]+=delta[i]*delta[j]
    counts['streaming_basis_comparisons']+=1
for i in range(2):
    for j in range(2):assert abs(streamcov[i][j]-float(cov[i][j]))<1e-12

# The class is held fixed across a whole alignment in the second experiment.
# Enumerate source score patterns, then their independent products, without using
# the factor or covariance formulas to form this oracle.
def category_patterns(model,cat):
    r,n=model['r'],len(cat['parents']); dist={}
    for h in itertools.product(range(r),repeat=n):
        prob=cat['root'][h[0]]
        for v in range(1,n):prob*=cat['P'][v][h[cat['parents'][v]]][h[v]]
        obs=tuple(model['scores'][i][h[0]][h[v]] for i,v in enumerate(cat['refs']))
        dist[obs]=dist.get(obs,Q(0))+prob
    return {a:p for a,p in dist.items() if p}

def averaged_patterns(dist,L):
    out={};m=len(next(iter(dist)))
    for pats in itertools.product(dist,repeat=L):
        prob=Q(1)
        for pat in pats:prob*=dist[pat]
        obs=tuple(sum(pat[i] for pat in pats)/L for i in range(m))
        out[obs]=out.get(obs,Q(0))+prob
    return out

def pattern_cov(dist):
    m=len(next(iter(dist)));assert sum(dist.values())==1
    mu=[sum(p*x[i] for x,p in dist.items()) for i in range(m)]
    return [[sum(p*x[i]*x[j] for x,p in dist.items())-mu[i]*mu[j] for j in range(m)] for i in range(m)]

L=3
sitepat={};globalpat={}
within=[[Q(0)]*2 for _ in range(2)]
for cat in m['cats']:
    dist=category_patterns(m,cat);cc=pattern_cov(dist)
    for i in range(2):
        for j in range(2):within[i][j]+=cat['weight']*cc[i][j]
    for x,p in dist.items():sitepat[x]=sitepat.get(x,Q(0))+cat['weight']*p
    for x,p in averaged_patterns(dist,L).items():globalpat[x]=globalpat.get(x,Q(0))+cat['weight']*p
sitecov=pattern_cov(averaged_patterns(sitepat,L));globalcov=pattern_cov(globalpat)
for i in range(2):
    for j in range(2):
        assert sitecov[i][j]==cov[i][j]/L
        assert globalcov[i][j]==within[i][j]/L+cov[i][j]-within[i][j]
assert sitecov[0][1]==Q(1,384) and globalcov[0][1]==Q(1,128)
for scope,target in [('site',sitecov),('alignment',globalcov)]:
    stream=[[0.0]*2 for _ in range(2)]
    count=nnoise+(len(m['cats']) if scope=='alignment' else 0)
    for k in range(count):
        d=sampler.draw(Basis(k),sites=L,center=[0.,0.],class_scope=scope)
        for i in range(2):
            for j in range(2):stream[i][j]+=d[i]*d[j]
        counts['streaming_basis_comparisons']+=1
    for i in range(2):
        for j in range(2):assert abs(stream[i][j]-float(target[i][j]))<1e-12
    counts['global_site_scope_checks']+=1

# Different source topologies and vertex counts, with reference-label remapping.
obj2={'states':2,'parents':[None,0,0],'references':[1,2],
 'classes':[{'weight':Q(1,3),'root':[Q(1,3),Q(2,3)],'transitions':[None,jc(Q(1,2),2),jc(Q(1,3),2)]},
 {'weight':Q(2,3),'root':[Q(1,4),Q(3,4)],'parents':[None,0,1,1],
  'references':[3,2],'transitions':[None,jc(Q(3,4),2),jc(Q(1,2),2),jc(Q(1,4),2)]}]}
validate(obj2);counts['different_size_classes']+=1

def branch_law(model, sites, scope):
    """Exhaust the weighted outcomes of the count sampler on a small tree."""
    class More(Exception):
        pass

    def branch(rng, cuts, n):
        row = [0] * len(cuts)
        for _ in range(n):
            try:
                selected = next(rng)
            except StopIteration:
                raise More(cuts)
            row[selected] += 1
        return row

    todo = [((), Q(1))]
    out = {}
    sampler = FiniteSampler(model)
    while todo:
        prefix, weight = todo.pop()
        try:
            value = tuple(sampler.draw(iter(prefix), sites, scope, split=branch))
        except More as exc:
            cuts, = exc.args
            for i, (low, high) in enumerate(zip((0,) + cuts, cuts)):
                if low < high:
                    todo.append((prefix+(i,), weight*Q(high-low, cuts[-1])))
        else:
            out[value] = out.get(value, Q(0)) + weight
    assert sum(out.values()) == 1
    return out


def source_law(model, sites, scope):
    result = {}
    for cat in model['cats']:
        if not cat['weight']:
            continue
        law = category_patterns(model, cat)
        if scope == "alignment":
            law = averaged_patterns(law, sites)
        for x, p in law.items():
            result[x] = result.get(x, Q(0)) + cat['weight']*p
    return averaged_patterns(result, sites) if scope == "site" else result


# The queried references have a shared random ancestor in one class.
for obj3 in (obj2, dict(obj2, references=[2, 2],
                        scores=[[[1, -1], [2, 0]], [[0, 1], [1, 0]]])):
    test = load_model(dumpable(obj3))
    for scope in ("site", "alignment"):
        assert branch_law(test, 2, scope) == source_law(test, 2, scope)
        oracle = source_law(test, 2, scope)
        for _ in range(50):
            assert tuple(FiniteSampler(test).draw(rng, 2, scope)) in oracle
        assert sum(placement_support(FiniteSampler(test), lambda x: x[0] <= x[1],
                                     rng, 2, 17, scope).values()) == 1

class Cycle:
    def __init__(self):
        self.counter = 0

    def randrange(self, d):
        assert self.counter < d
        self.counter += 1
        return self.counter-1


assert tally(Cycle(), tickets([Q(0), Q(1, 3), Q(0), Q(1, 2), Q(1, 6)]), 6) == [0, 2, 0, 3, 1]
fixture = jc_placement([None, 0, 1, 1], [2, 3], [None, 0.2, 0.0, 0.0])
assert all(a == b for a, b in [FiniteSampler(fixture).draw(rng, 50) for _ in range(40)])
assert jc_distance(Q(3, 4)) is None and jc_distance(Q(1)) is None
assert jc_distance(Q(0)) == 0 and jc_distance(Q(3, 4)-Q(1, 10**25)) > 0
assert jc_distance(Q(1, 4)) > 0

out={'passed':True,'finite_joint_law':'matches full enumeration in both class scopes','counts':counts,'rate_mixture_example':{'mean':dumpable(mean),'covariance':dumpable(cov),'three_site_iid_covariance':dumpable(sitecov),'three_site_global_class_covariance':dumpable(globalcov)},
     'notes':'Rational source enumeration and deterministic basis checks for the Gaussian sampler.'}
Path(__file__).with_name('results.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
