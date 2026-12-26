"""Independent clade-set, path-packing and exhaustive cut checks."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from solver import Tree, sensitivity, pack, solve, weighted_mast, local_min, matched_capacities, solve_edge


@lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return labels
    ans = []
    for size in range(1,len(labels)):
        for ex in combinations(labels[1:],size-1):
            left = (labels[0],*ex)
            right = tuple(set(labels)-set(left))
            ans += [(a,b) for a in trees(left) for b in trees(right)]
    return tuple(ans)


def allsubs(labels):
    for n in range(len(labels)+1):
        yield from map(frozenset,combinations(sorted(labels),n))


def clades(t):
    if isinstance(t,int):
        return {frozenset([t])}
    a,b = map(clades,t)
    return a|b|{frozenset.union(*a,*b)}


def restrict(cl, keep):
    return {a & keep for a in cl if a & keep}


def restricted_opt(left,right,g,ell):
    X = frozenset.union(*left)
    best = None
    for G in allsubs(X):
        if len(G) > g or G == X:
            continue
        rem = X-G
        a,b = restrict(left,rem),restrict(right,rem)
        groups = [C for C in a&b if len(C)>1]
        owner = {x:min((C for C in groups if x in C),key=len,default=rem) for x in rem}
        for D in allsubs(rem):
            keep = rem-D
            if not keep or any(C<=D for C in groups):
                continue
            if any(sum(owner[x]==C for x in D)>ell for C in groups):
                continue
            if restrict(a,keep)==restrict(b,keep):
                total = len(G)+len(D)
                best = total if best is None else min(best,total)
    return best


def tree_graph(expr):
    graph,leaf = {},{}
    def visit(t, parent=None):
        idx = len(graph)
        graph[idx] = []
        if parent is not None:
            graph[parent].append(idx)
            graph[idx].append(parent)
        if isinstance(t,int):
            leaf[t] = idx
        else:
            for child in t:
                visit(child,idx)
    visit(expr)
    return graph,leaf


def full_hulls(a,b,x):
    g,leaf = tree_graph(x)
    def path(s,t,p=None):
        if s==t:
            return {s}
        for z in g[s]:
            if z!=p:
                rest=path(z,t,s)
                if rest:
                    return rest|{s}
        return set()
    ans = {}
    for q in combinations(leaf,3):
        Q = frozenset(q)
        if restrict(a,Q)!=restrict(b,Q):
            v,w,z = [leaf[t] for t in q]
            ans[Q] = sum(1<<i for i in path(v,w)|path(v,z))
    return ans


def brute_packing(masks):
    available = set(masks)
    @lru_cache(None)
    def opt(used):
        return max((1+opt(used|x) for x in available if not x&used),default=0)
    return opt(0)


def check_pack(a,b,T,U):
    hulls = full_hulls(a,b,T.expr)
    chosen,_ = pack(T,U)
    used=0
    for q in chosen:
        mask=hulls[frozenset(q)]
        assert not mask&used
        used |= mask
    assert len(chosen)==brute_packing(hulls.values())


def maps_of_forests(T):
    """All topological forest signatures from explicit cuts of the unplanted input."""
    g,leaf = tree_graph(T.expr)
    edges = [(v,w) for v,N in g.items() for w in N if v<w]
    taxon = {v:x for x,v in leaf.items()}
    cl=clades(T.expr)
    out={}
    for bits in range(1<<len(edges)):
        blocked={e for i,e in enumerate(edges) if bits&(1<<i)}
        seen=set()
        pieces=[]
        for i in g:
            if i in seen:
                continue
            stack=[i]
            keep=set()
            seen.add(i)
            while stack:
                v=stack.pop()
                if v in taxon:
                    keep.add(taxon[v])
                for w in g[v]:
                    if w not in seen and tuple(sorted((v,w))) not in blocked:
                        stack.append(w)
                        seen.add(w)
            if keep:
                pieces.append(frozenset(restrict(cl,keep)))
        key=frozenset(pieces)
        val=len(blocked)
        out[key]=min(val,out.get(key,val))
    return out


def check_pair(x,y,g=1,ell=1):
    a,b,T,F,fa=x
    c,d,U,J,fb=y
    check_pack(a,c,T,U)
    initial,rank=sensitivity(T,U)
    assert initial==sum(len(S)>=2 for S in a&c)
    for z in b:
        assert rank[z]==sum(len(S)>=2 for S in restrict(a,b-{z}) & restrict(c,b-{z}))
    out=solve(T,U,g,ell)
    witness=out['witness']
    ans=witness['cuts'] if witness else None
    assert ans==restricted_opt(a,c,g,ell)
    best=min(max(fa[k],fb[k]) for k in fa.keys() & fb.keys())
    assert out['lower_bound']<=best
    if witness:
        deleted=set(witness['global_cuts'])
        for cut in witness['local_cuts']:
            assert len(cut['cuts'])<=ell
            deleted.update(cut['cuts'])
        assert restrict(a,b-deleted)==restrict(c,b-deleted) and len(deleted)==ans and best<=ans
    if out['unrestricted_optimal']:
        assert ans==best
    init,caps=matched_capacities(T,U)
    assert init==initial
    expected=restricted_opt(a,c,0,ell)
    for v,value in caps.items():
        C=frozenset.union(*clades(T.exprs[v]))
        assert C in a&c and C!=b
        count=0
        total=1
        for part in [C,b-C]:
            lft,rgt=restrict(a,part),restrict(c,part)
            count+=sum(len(S)>=2 for S in lft&rgt)
            cuts=restricted_opt(lft,rgt,0,ell)
            if total is not None:
                total=total+cuts if cuts is not None else None
        assert count==value
        if total is not None:
            expected=min(expected,total) if expected is not None else total
    assert len(caps)==len((a&c)-{b})
    shared=solve_edge(T,U,ell)
    actual=shared['witness']
    assert (actual['cuts'] if actual else None)==expected
    if shared['unrestricted_optimal']:
        assert actual['cuts']==best
    # Protected-marker MAST versus explicitly enumerated allowed ordinary deletions.
    for X,Y in [(F,J)]:
        allow=X.leaf.keys()-{-1,-2}
        optimum=min((len(D) for D in allsubs(allow)
                     if restrict(a,b-D)==restrict(c,b-D)),default=None)
        for budget in [1,3]:
            pred=optimum if optimum is not None and optimum<=budget else None
            for f in [local_min,weighted_mast]:
                val=f(X,Y,budget)
                assert (len(val) if val is not None else None)==pred


def mark(t):
    if isinstance(t,int):
        return -t if t in (1,2) else t
    return tuple(map(mark,t))


def random_tree(n,rng):
    pool=list(range(1,n+1))
    while len(pool)>1:
        a=pool.pop(rng.randrange(len(pool)))
        b=pool.pop(rng.randrange(len(pool)))
        pool.append((a,b))
    return pool[0]


if __name__=='__main__':
    cnt=0
    for n in range(1,6):
        taxa=frozenset(range(1,n+1))
        data=[]
        for expr in trees(tuple(sorted(taxa))):
            T=Tree(expr)
            data.append((clades(expr),taxa,T,Tree(mark(expr)),maps_of_forests(T)))
        for x in data:
            for y in data:
                check_pair(x,y)
                cnt+=1
    rng=Random(20261201)
    for n in range(6,13):
        for _ in range(55):
            a,b=(random_tree(n,rng) for _ in range(2))
            check_pack(clades(a),clades(b),Tree(a),Tree(b))
    print(f'{cnt} ordered pairs through five taxa: exhaustive restricted optimum, unrestricted edge cuts, all single-deletion/edge capacities, packing, both local solvers and matched-edge optimization.')
    print('385 further exact packing comparisons on six through twelve taxa.')
