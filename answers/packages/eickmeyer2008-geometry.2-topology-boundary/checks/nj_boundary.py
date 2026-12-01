"""Exact small-instance NJ topology radius and polynomial block certificates.

All distances use one Euclidean coordinate per unordered taxon pair. Only the
Python standard library is needed. Public APIs return squared radii.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations


def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(a,k): return tuple(x*k for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))


class Geometry:
    def __init__(self, n):
        self.n = n
        self.edges = list(combinations(range(n),2))
        self.zero = (F(0),)*len(self.edges)
        self.start = tuple(tuple(F(i==j) for j in range(n)) for i in range(n))

    @lru_cache(None)
    def d(self,a,b):
        return tuple(a[i]*b[j]+a[j]*b[i] for i,j in self.edges)

    @lru_cache(None)
    def forms(self, state):
        edges = list(combinations(state,2))
        row = {a:self.zero for a in state}
        for a,b in edges:
            dij = self.d(a,b)
            row[a],row[b] = add(row[a],dij),add(row[b],dij)
        return {frozenset((a,b)):sub(scale(self.d(a,b),len(state)-2),add(row[a],row[b]))
                for a,b in edges}

    def normal(self,state,e,g):
        forms = self.forms(state)
        return sub(forms[e],forms[g])


def merge(state,pair):
    a,b=pair
    return tuple(x for x in state if x not in pair)+(scale(add(a,b),F(1,2)),)


def split_key(pair,n):
    mask=sum(1<<i for i in range(n) if any(a[i] for a in pair))
    return min(mask,((1<<n)-1)^mask)


def nj_tree(geom,data):
    state=geom.start
    splits=set()
    while len(state)>3:
        forms=geom.forms(state)
        best=min(forms,key=lambda e:dot(forms[e],data))
        splits.add(split_key(best,geom.n))
        state=merge(state,best)
    return frozenset(splits)


def nonredundant_rows(forms,e):
    return tuple(dict.fromkeys(sub(v,forms[e]) for v in forms.values() if v!=forms[e]))


def solve(A,b):
    aug=[list(row)+[val] for row,val in zip(A,b)]
    for c in range(len(b)):
        pivot=next((i for i in range(c,len(b)) if aug[i][c]),None)
        if pivot is None: return None
        aug[c],aug[pivot]=aug[pivot],aug[c]
        div=aug[c][c]
        aug[c]=[v/div for v in aug[c]]
        for i in range(len(b)):
            if i!=c:
                val=aug[i][c]
                aug[i]=[x-val*y for x,y in zip(aug[i],aug[c])]
    return tuple(row[-1] for row in aug)


def projection_sq(data,rows):
    """Project onto N x >= 0 via exact rational KKT active sets (small n)."""
    rows=tuple(dict.fromkeys(rows))
    if all(dot(r,data)>=0 for r in rows): return F(0)
    gram=[[dot(i,j) for j in rows] for i in rows]
    rhs=[-dot(r,data) for r in rows]
    for k in range(1,min(len(rows),len(data))+1):
        for idx in combinations(range(len(rows)),k):
            lam=solve([[gram[i][j] for j in idx] for i in idx],[rhs[i] for i in idx])
            if lam is None or min(lam)<0: continue
            if any(sum(v*gram[i][j] for v,j in zip(lam,idx))<rhs[i]
                   for i in range(len(rows))): continue
            return sum(v*rhs[j] for v,j in zip(lam,idx))
    raise AssertionError('projection KKT certificate missing')


def boundary_sq(geom,data,full=False):
    """Return exact squared radius, number of solved projection problems.
    full=True independently keeps the entire wrong history to its terminal.
    """
    target=nj_tree(geom,data)
    best=None
    solved=0
    def walk(state,rows,bad):
        nonlocal solved,best
        if len(state)==3 or (bad and not full):
            if bad:
                val=projection_sq(data,rows)
                solved+=1
                best=val if best is None else min(best,val)
            return
        forms=geom.forms(state)
        seen=set()
        for e,q in forms.items():
            if q in seen: continue
            seen.add(q)
            walk(merge(state,e), rows+nonredundant_rows(forms,e),
                 bad or split_key(e,geom.n) not in target)
    walk(geom.start,(),False)
    return best,solved


def block_radius(geom,state,pairs,data,epsilon=F(1,10),exhaustive=False):
    """Bracket squared radius of one block; epsilon is a rational in (0,1].
    'pairs' are disjoint pairs of active cluster vertices, with at least four
    active clusters left after the block. True block choices use their order
    only to select the witnessing unjoined cherry.
    """
    if not (0<epsilon<=1): raise ValueError('epsilon must belong to (0,1]')
    B=[frozenset(g) for g in pairs]
    if not B or any(len(g)!=2 for g in B) or sum(map(len,B))!=len(set().union(*B)):
        raise ValueError('a block must have nonempty disjoint pairs')
    if not set().union(*B)<=set(state) or len(state)-len(B)<4:
        raise ValueError('invalid block or fewer than four surviving clusters')
    rep=[scale(add(*g),F(1,2)) for g in B]
    catalogue=tuple(state)+tuple(rep)
    lo=hi=None
    def update(a,b):
        nonlocal lo,hi
        lo=a if lo is None else min(lo,a)
        hi=b if hi is None else min(hi,b)
    def stage(joined):
        s=state
        for j in sorted(joined): s=merge(s,B[j])
        return s
    @lru_cache(None)
    def normal(F0,e,g): return geom.normal(stage(F0),e,g)
    for gidx,g in enumerate(B):
        for edge in combinations(catalogue,2):
            e=frozenset(edge)
            if e in B: continue
            fixed=set(range(gidx))
            absent={gidx}
            for j,group in enumerate(B):
                if rep[j] in e: fixed.add(j)
                if group&e: absent.add(j)
            if fixed & absent: continue
            free=sorted(set(range(len(B)))-fixed-absent)
            f=frozenset(fixed)
            n0=normal(f,e,g)
            H=sub(geom.d(*e),geom.d(*g))
            u=[scale(add(sub(normal(f|{j},e,g),n0),H),2) for j in free]
            vals=[dot(v,v) for v in u]
            V=sum(vals)
            k0=n0
            for v in u: k0=add(k0,v)
            p=[dot(v,data)/2 for v in u]
            # The bounded square-norm range permits an additive discretization.
            step=epsilon*V/(4*len(free)) if free and V else F(1)
            units=[(3*v/4)//step for v in vals]
            # A minimal margin cost and its true removed squared norm per bin.
            dp={(0,0):(F(0),F(0))}
            for pi,vi,ui in zip(p,vals,units):
                nd=dict(dp)
                for (n,q),(c,removed) in dp.items():
                    key=(n+1,q+ui)
                    if key not in nd or c+pi<nd[key][0]:
                        nd[key]=(c+pi,removed+3*vi/4)
                dp=nd
            if exhaustive:
                for n in range(len(free)+1):
                    for J in combinations(free,n):
                        v=normal(f|set(J),e,g)
                        v2=dot(v,v)
                        if v2:
                            r=max(F(0),dot(v,data))**2/v2
                            update(r,r)
                continue
            for (s,q),(c,removed) in dp.items():
                K=sub(k0,scale(H,s))
                C=dot(K,K)
                numerator=dot(sub(n0,scale(H,s)),data)+c
                maximum=C+V-step*q
                actual=C+V-removed
                if actual==0: continue
                num2=max(F(0),numerator)**2
                update(num2/maximum,num2/actual)
    return lo,hi


def final_sq(geom,state,data,split):
    forms=geom.forms(state)
    g=next(e for e in forms if split_key(e,geom.n)==split)
    rows=nonredundant_rows(forms,g)
    if any(dot(r,data)<0 for r in rows):
        raise ValueError('the input is outside the prescribed final quartet region')
    return min(dot(r,data)**2/dot(r,r) for r in rows)


def root_upper_sq(geom,data,target):
    forms=geom.forms(geom.start)
    candidates=[]
    for e,q in forms.items():
        if split_key(e,geom.n) in target: continue
        side={i for i in range(geom.n) if any(v[i] for v in e)}
        h=tuple(F((i in side)!=(j in side)) for i,j in geom.edges)
        rows=nonredundant_rows(forms,e)
        assert all(dot(r,h)>0 for r in rows)
        t=max([F(0)]+[-dot(r,data)/dot(r,h) for r in rows])
        candidates.append(t*t*dot(h,h))
    return min(candidates)


def anytime_sq(geom,data,budget=None):
    """Globally valid squared-distance interval after each prefix expansion."""
    from heapq import heappop,heappush
    from itertools import count
    target=nj_tree(geom,data)
    upper=root_upper_sq(geom,data,target)
    ticket=count()
    queue=[(F(0),next(ticket),geom.start,())]
    expanded=0
    while queue and queue[0][0]<upper and (budget is None or expanded<budget):
        _,_,state,prefix=heappop(queue)
        expanded+=1
        forms=geom.forms(state)
        seen=set()
        for e,q in forms.items():
            if q in seen: continue
            seen.add(q)
            rows=prefix+nonredundant_rows(forms,e)
            isbad=split_key(e,geom.n) not in target
            if not isbad and len(state)==4: continue
            val=projection_sq(data,rows)
            if val>=upper: continue
            if isbad: upper=val
            else: heappush(queue,(val,next(ticket),merge(state,e),rows))
    return min(upper,queue[0][0]) if queue else upper,upper,expanded


def schedule_sq(geom,data,epsilon=F(1,10),singletons=False):
    """Propose blocks from the literal NJ trace and return a full-topology bracket."""
    state=geom.start
    lower=None
    while len(state)>4:
        trail=state
        occupied=set()
        batch=[]
        while len(trail)>4:
            forms=geom.forms(trail)
            e=min(forms,key=lambda p:dot(forms[p],data))
            if any(a not in state or a in occupied for a in e): break
            batch.append(e)
            occupied.update(e)
            trail=merge(trail,e)
            if singletons: break
        a,_=block_radius(geom,state,batch,data,epsilon)
        lower=a if lower is None else min(lower,a)
        state=trail
    forms=geom.forms(state)
    g=min(forms,key=lambda p:dot(forms[p],data))
    final=final_sq(geom,state,data,split_key(g,geom.n))
    if lower is None or final<lower: return final,final
    return min(lower,final),root_upper_sq(geom,data,nj_tree(geom,data))


if __name__=='__main__':
    import argparse,json
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int,help='number of labels, at least four')
    parser.add_argument('distances',help='JSON list of distances in lexicographic pair order')
    parser.add_argument('--epsilon',type=F,default=F(1,10))
    parser.add_argument('--prefix-budget',type=int,default=0,
                        help='expensive exact prefix expansions (default zero)')
    args=parser.parse_args()
    geom=Geometry(args.n)
    data=tuple(F(str(v)) for v in json.loads(args.distances,parse_float=str))
    if args.n<4 or len(data)!=len(geom.edges): parser.error('invalid n or distance count')
    low,high=schedule_sq(geom,data,args.epsilon)
    if args.prefix_budget and low<high:
        p,q,_=anytime_sq(geom,data,args.prefix_budget)
        low,high=max(low,p),min(high,q)
    print(json.dumps(dict(lower_squared=str(low),upper_squared=str(high),exact=low==high)))
