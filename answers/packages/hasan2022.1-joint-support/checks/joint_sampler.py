#!/usr/bin/env python3
"""Joint score sampling by finite state counts or a Gaussian covariance factor."""
from __future__ import annotations
import argparse
from bisect import bisect_right
from fractions import Fraction as Q
import itertools
import json
import math
import random


def frac(x):
    return Q(str(x))


def load_model(obj):
    r = obj['states']
    parents = obj['parents']
    if type(r) is not int or r < 1 or not parents or parents[0] is not None:
        raise ValueError('positive state count and root with null parent required')
    if any(type(p) is not int or not 0 <= p < v for v,p in enumerate(parents[1:],1)):
        raise ValueError('parents must precede their children')
    refs = obj['references']
    if any(type(v) is not int or not 0 <= v < len(parents) for v in refs):
        raise ValueError('reference indices must be existing vertices')
    cats = []
    for c in obj['classes']:
        weight = frac(c['weight'])
        root = list(map(frac,c['root']))
        cp = c.get('parents',parents)
        cr = c.get('references',refs)
        if not cp or cp[0] is not None or any(type(p) is not int or not 0<=p<v for v,p in enumerate(cp[1:],1)):
            raise ValueError('each class requires parent-before-child order')
        if len(cr)!=len(refs) or any(type(v) is not int or not 0<=v<len(cp) for v in cr):
            raise ValueError('each class must map every output reference to a vertex')
        if not c['transitions'] or c['transitions'][0] is not None:
            raise ValueError("the root transition must be null")
        P = [None]+[[list(map(frac,row)) for row in a] for a in c['transitions'][1:]]
        if len(root)!=r or any(x<0 for x in root) or sum(root)!=1 or weight<0:
            raise ValueError('invalid class/root probabilities')
        if len(P)!=len(cp):
            raise ValueError('one transition per nonroot vertex required')
        for K in P[1:]:
            if len(K)!=r or any(len(row)!=r or any(x<0 for x in row) or sum(row)!=1 for row in K):
                raise ValueError('invalid stochastic transition')
        cats.append({'weight':weight,'root':root,'P':P,'parents':cp,'refs':cr})
    if sum(c['weight'] for c in cats)!=1:
        raise ValueError('class probabilities must sum to one')
    score = obj.get('scores', [[[int(q!=b) for b in range(r)] for q in range(r)] for _ in refs])
    score = [[[frac(x) for x in row] for row in s] for s in score]
    if len(score)!=len(refs) or any(len(s)!=r or any(len(row)!=r for row in s) for s in score):
        raise ValueError('scores must have shape references x query states x tip states')
    return {'r':r,'parents':parents,'refs':refs,'cats':cats,'scores':score}


def expand_classes(model):
    """Condition each category on the query nucleotide."""
    r=model['r']
    out=[]
    for category,cat in enumerate(model['cats']):
        n=len(cat['parents'])
        for q in range(r):
            weight=cat['weight']*cat['root'][q]
            if not weight: continue
            pi=[[Q(int(a==q)) for a in range(r)]]
            for v in range(1,n):
                p=cat['parents'][v]
                pi.append([sum(pi[p][a]*cat['P'][v][a][b] for a in range(r)) for b in range(r)])
            mu=[sum(pi[v][b]*model['scores'][i][q][b] for b in range(r)) for i,v in enumerate(cat['refs'])]
            out.append({'category':category,'weight':weight,'q':q,'pi':pi,'P':cat['P'],'mu':mu,'parents':cat['parents'],'refs':cat['refs']})
    return out


def moments_factor(model):
    """Build the dense reference factor for small examples."""
    r,n,m=model['r'],len(model['parents']),len(model['refs'])
    classes=expand_classes(model)
    mu=[sum(c['weight']*c['mu'][i] for c in classes) for i in range(m)]
    factors=[]
    for c in classes:
        n=len(c['parents'])
        for edge in range(1,n):
            par=c['parents'][edge]
            for a in range(r):
                for b in range(r):
                    var=c['weight']*c['pi'][par][a]*c['P'][edge][a][b]
                    if not var: continue
                    G=[[Q(0)]*r for _ in range(n)]
                    G[edge]=[Q(int(d==b))-c['P'][edge][a][d] for d in range(r)]
                    for v in range(edge+1,n):
                        p=c['parents'][v]
                        G[v]=[sum(c['P'][v][s][d]*G[p][s] for s in range(r)) for d in range(r)]
                    col=[sum(model['scores'][i][c['q']][d]*G[v][d] for d in range(r)) for i,v in enumerate(c['refs'])]
                    factors.append((var,col))
        factors.append((c['weight'],[c['mu'][i]-mu[i] for i in range(m)]))
    cov=[[sum(var*col[i]*col[j] for var,col in factors) for j in range(m)] for i in range(m)]
    return mu,cov,factors


def source_moments(model):
    """Independent literal complete-state enumeration of the source Markov law."""
    r,n,m=model['r'],len(model['parents']),len(model['refs'])
    mass=Q(0); mu=[Q(0)]*m; cross=[[Q(0)]*m for _ in range(m)]
    for cat in model['cats']:
        n=len(cat['parents'])
        for h in itertools.product(range(r),repeat=n):
            p=cat['weight']*cat['root'][h[0]]
            for v in range(1,n):
                p*=cat['P'][v][h[cat['parents'][v]]][h[v]]
            if not p: continue
            mass+=p
            obs=[model['scores'][i][h[0]][h[v]] for i,v in enumerate(cat['refs'])]
            for i in range(m):
                mu[i]+=p*obs[i]
                for j in range(m): cross[i][j]+=p*obs[i]*obs[j]
    cov=[[cross[i][j]-mu[i]*mu[j] for j in range(m)] for i in range(m)]
    return mass,mu,cov


class JointSampler:
    """Preprocess/draw O(sum_c r^2 n_c + C r m) arithmetic operations.

    Model storage O(sum_c r^2 n_c + C r m), O(max_c n_c r+m) working storage.
    C counts query-state-conditioned classes. Distinct reference vertices give
    m<=n_c and the familiar O(C r^2 n) bound when every n_c<=n.
    """
    def __init__(self,model):
        self.model=model; self.classes=expand_classes(model)
        r,n=model['r'],len(model['parents']); m=len(model['refs'])
        self.mean=[float(sum(c['weight']*c['mu'][i] for c in self.classes)) for i in range(m)]
        self.category_means=[[0.0]*m for _ in model['cats']]
        for c in self.classes:
            g=c['category']; conditional_weight=float(c['weight']/model['cats'][g]['weight'])
            for i in range(m):
                self.category_means[g][i]+=conditional_weight*float(c['mu'][i])
        self.cache=[]
        for c in self.classes:
            n=len(c['parents'])
            P=[None]+[[list(map(float,row)) for row in K] for K in c['P'][1:]]
            sigma=[None]+[[[math.sqrt(float(c['pi'][c['parents'][v]][a]*c['P'][v][a][b])) for b in range(r)] for a in range(r)] for v in range(1,n)]
            score=[list(map(float,s[c['q']])) for s in model['scores']]
            self.cache.append((math.sqrt(float(c['weight'])),P,sigma,score,[float(x) for x in c['mu']],c['parents'],c['refs'],c['category']))

    def draw(self,rng,sites=1,scale=None,center=None,class_scope='site'):
        if sites<=0: raise ValueError('sites must be positive')
        if class_scope not in ['site','alignment']: raise ValueError('class_scope must be site or alignment')
        model=self.model;r,n=model['r'],len(model['parents']);m=len(model['refs'])
        out=[0.0]*m
        for rootweight,P,sigma,score,cmu,parents,refs,category in self.cache:
            n=len(parents)
            G=[[0.0]*r for _ in range(n)]  # conditional query state is deterministic
            for v in range(1,n):
                par=parents[v]
                eps=[0.0]*r
                for a in range(r):
                    t=[sigma[v][a][b]*rng.gauss(0,1) for b in range(r)]
                    row=sum(t)
                    for b in range(r): eps[b]+=t[b]-P[v][a][b]*row
                for b in range(r):
                    G[v][b]=sum(P[v][a][b]*G[par][a] for a in range(r))+eps[b]
            z=rng.gauss(0,1)
            classcenter=self.mean if class_scope=='site' else self.category_means[category]
            for i,v in enumerate(refs):
                out[i]+=rootweight*(sum(score[i][b]*G[v][b] for b in range(r))+(cmu[i]-classcenter[i])*z)/math.sqrt(sites)
        if class_scope=='alignment':
            for g,cat in enumerate(model['cats']):
                z=rng.gauss(0,1)
                for i in range(m):
                    out[i]+=math.sqrt(float(cat['weight']))*(self.category_means[g][i]-self.mean[i])*z
        scale=[1.0]*m if scale is None else scale
        center=self.mean if center is None else center
        if len(scale)!=m or len(center)!=m: raise ValueError('scales/centers must match references')
        return [center[i]+scale[i]*out[i] for i in range(m)]


def jc(u,r=4):
    u=frac(u)
    return [[(1-u)/r+u*int(a==b) for b in range(r)] for a in range(r)]


def dumpable(obj):
    if isinstance(obj,Q): return str(obj)
    if isinstance(obj,dict):return {k:dumpable(v) for k,v in obj.items()}
    if isinstance(obj,list):return [dumpable(v) for v in obj]
    return obj


def tickets(probabilities):
    """Cumulative integer endpoints for one rational categorical law."""
    d = math.lcm(*(p.denominator for p in probabilities))
    cuts = tuple(itertools.accumulate(int(p*d) for p in probabilities))
    if not cuts or cuts[-1] != d or any(p < 0 for p in probabilities):
        raise ValueError("invalid probabilities")
    return cuts


def tally(rng, cuts, n):
    row = [0] * len(cuts)
    for _ in range(n):
        row[bisect_right(cuts, rng.randrange(cuts[-1]))] += 1
    return row


class FiniteSampler:
    """Sample score averages from the finite model using integer counts."""

    def __init__(self, model):
        self.model = model
        self.weights = tickets([cat["weight"] for cat in model["cats"]])
        self.tables = []
        for cat in model["cats"]:
            edges = [None] + [[tickets(row) for row in P] for P in cat["P"][1:]]
            self.tables.append((tickets(cat["root"]), edges))

    def draw(self, rng, sites=1, class_scope="site", *, split=tally):
        if type(sites) is not int or sites <= 0:
            raise ValueError("sites must be a positive integer")
        if class_scope == "site":
            sizes = split(rng, self.weights, sites)
        elif class_scope == "alignment":
            sizes = [sites*k for k in split(rng, self.weights, 1)]
        else:
            raise ValueError("invalid class scope")
        r = self.model["r"]
        total = [Q(0)] * len(self.model["refs"])
        for n, cat, (root, edges) in zip(sizes, self.model["cats"], self.tables):
            if not n:
                continue
            for q, count in enumerate(split(rng, root, n)):
                if not count:
                    continue
                rows = [[count if q == j else 0 for j in range(r)]]
                for v, parent in enumerate(cat["parents"][1:], 1):
                    child = [0] * r
                    for a, k in enumerate(rows[parent]):
                        if k:
                            batch = split(rng, edges[v][a], k)
                            for b, amount in enumerate(batch):
                                child[b] += amount
                    rows.append(child)
                for i, v in enumerate(cat["refs"]):
                    total[i] += sum(s*c for s, c in zip(self.model["scores"][i][q], rows[v]))
        return [x/sites for x in total]


def placement_support(sampler, decide, rng, sites, replicates, class_scope="site"):
    """Count every decision, including any tie or failure label returned by decide."""
    if type(replicates) is not int or replicates <= 0:
        raise ValueError("replicates must be a positive integer")
    counts = {}
    for _ in range(replicates):
        result = decide(sampler.draw(rng, sites, class_scope))
        counts[result] = counts.get(result, 0) + 1
    return {label: Q(count, replicates) for label, count in counts.items()}


def jc_placement(parents, references, lengths):
    """Root the supplied parent-first placement at the query, with null root length."""
    if not lengths or lengths[0] is not None or len(lengths) != len(parents):
        raise ValueError("give a null root length and each child edge length")
    if any(not math.isfinite(x) or x < 0 for x in lengths[1:]):
        raise ValueError("lengths must be finite and nonnegative")
    kernels = [None] + [jc(Q(math.exp(-4 * float(d) / 3))) for d in lengths[1:]]
    return load_model(dict(states=4, parents=parents, references=references,
                           classes=[dict(weight=1, root=[Q(1, 4)]*4, transitions=kernels)]))


def jc_distance(h):
    """Return a saturation flag outside the finite JC domain."""
    h = Q(h)
    if h < 0 or h > 1:
        raise ValueError("expected mismatch proportion")
    if 4*h >= 3:
        return None
    if 4*h < 2:
        return -0.75 * math.log1p(-float(4*h/3)) if h else 0.0
    remaining = 1 - 4*h/3
    return 0.75 * (math.log(remaining.denominator) - math.log(remaining.numerator))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('model');p.add_argument('--replicates',type=int,default=5)
    p.add_argument('--sites',type=int,default=1000);p.add_argument('--seed',type=int,default=7)
    p.add_argument('--class-scope',choices=['site','alignment'],default='site',help='resample class each site, or choose once for the whole alignment')
    p.add_argument('--exact-moments',action='store_true',help='small-instance dense reference calculation')
    p.add_argument('--jc-linearization',action='store_true',help='scale score noise by 1/(1-4h/3) for mismatch scores')
    p.add_argument('--sampler', choices=['gaussian', 'finite'], default='gaussian')
    p.add_argument('--jc-distances', action='store_true', help='JC transform with null for saturation')
    args = p.parse_args()
    with open(args.model) as source:
        obj = json.load(source, parse_float=Q)
    if 'lengths' in obj:
        if set(obj) != {'lengths', 'parents', 'references'}:
            p.error('JC placement input requires just lengths, parents and references')
        model = jc_placement(obj['parents'], obj['references'], obj['lengths'])
    else:
        model = load_model(obj)
    if min(args.sites, args.replicates) < 1:
        p.error('positive site and replicate counts required')
    if args.jc_linearization and args.sampler != 'gaussian':
        p.error('linearization applies to Gaussian draws')
    if args.jc_distances and args.sampler != 'finite':
        p.error('exact mismatch correction applies to finite draws')
    if args.jc_distances or args.jc_linearization:
        if model['r'] != 4 or any(s[q][b] != int(q != b)
                for s in model['scores'] for q in range(4) for b in range(4)):
            p.error('JC correction requires four states and mismatch scores')
    if args.sampler == 'finite':
        rng = random.Random(args.seed)
        finite = FiniteSampler(model)
        draws = [finite.draw(rng, args.sites, args.class_scope) for _ in range(args.replicates)]
        out = dict(sampler='finite', class_scope=args.class_scope, replicates=dumpable(draws))
        if args.jc_distances:
            out['jc_distances'] = [[jc_distance(h) for h in draw] for draw in draws]
        if args.exact_moments:
            mu, cov, _ = moments_factor(model)
            out.update(exact_mean=dumpable(mu), exact_site_covariance=dumpable(cov))
        print(json.dumps(out, indent=2))
        return
    sampler=JointSampler(model);rng=random.Random(args.seed)
    scale=center=None
    if args.jc_linearization:
        if any(not 0<=h<.75 for h in sampler.mean): raise ValueError('JC correction requires model mismatch means below 3/4')
        scale=[1/(1-4*h/3) for h in sampler.mean]
        center=[-.75*math.log1p(-4*h/3) for h in sampler.mean]
    out={'status':'Gaussian covariance surrogate',
         'class_scope':args.class_scope,'expanded_classes':len(sampler.classes),'mean_scores':sampler.mean,
         'replicates':[sampler.draw(rng,args.sites,scale,center,args.class_scope) for _ in range(args.replicates)]}
    if args.exact_moments:
        mu,cov,_=moments_factor(model);out['exact_mean']=dumpable(mu);out['exact_site_covariance']=dumpable(cov)
    print(json.dumps(out,indent=2))

if __name__=='__main__':main()
