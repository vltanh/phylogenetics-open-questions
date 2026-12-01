"""Unrooted compatibility by dynamic programming on representative quartets.

Input JSON describes each unrooted tree as a nested array rooted at a chosen
internal vertex: the outer array has >=3 children and inner arrays >=2.
A leaf is a string. The command returns the exact yes/no decision.
"""
from functools import lru_cache
from itertools import combinations


def taxa(tree):
    if isinstance(tree,str): return [tree]
    return [a for child in tree for a in taxa(child)]


def parse(tree,ids):
    adj={}
    def walk(t,parent=None):
        if isinstance(t,str): v=ids[t]
        else:
            if not isinstance(t,list) or len(t)<(3 if parent is None else 2):
                raise ValueError('outer nodes require 3 children and inner nodes 2')
            v=-(len(adj)+1)
        if v in adj: raise ValueError('nonunique taxon in one tree')
        adj[v]=set()
        if parent is not None:
            adj[v].add(parent); adj[parent].add(v)
        if not isinstance(t,str):
            for c in t: walk(c,v)
        return v
    walk(tree)
    return adj


def rep_quartets(adj):
    @lru_cache(None)
    def rep(u,v):
        if v>=0: return v
        return min(rep(v,z) for z in adj[v] if z!=u)
    result=set()
    for u in adj:
        if u>=0: continue
        for v in adj[u]:
            if v>=u: continue
            left=[rep(u,z) for z in adj[u] if z!=v]
            right=[rep(v,z) for z in adj[v] if z!=u]
            for a,b in combinations(left,2):
                for c,d in combinations(right,2):
                    side=(1<<a)|(1<<b)
                    other=(1<<c)|(1<<d)
                    result.add((side|other,min(side,other)))
    return result


def bits(mask):
    while mask:
        p=mask & -mask
        yield p
        mask^=p


@lru_cache(None)
def rooted_clades(mask):
    """All unordered rooted binary shapes, given by their proper clades."""
    if mask.bit_count()<=1: return (frozenset(),)
    first=mask&-mask
    rest=mask^first
    sub=rest
    result=[]
    while sub:
        a=mask^sub; b=sub
        extra={x for x in (a,b) if x.bit_count()>1}
        for left in rooted_clades(a):
            for right in rooted_clades(b):
                result.append(frozenset(extra|left|right))
        sub=(sub-1)&rest
    return tuple(result)


@lru_cache(None)
def topologies(bag):
    """All unrooted binary topologies as canonical nontrivial split sides."""
    if bag.bit_count()<=3: return (frozenset(),)
    rest=bag^(bag&-bag)
    return tuple(frozenset(min(c,bag^c) for c in rooted) for rooted in rooted_clades(rest))


def restrict(tree,bag):
    result=set()
    for c in tree:
        a=c&bag; b=bag^a
        if min(a.bit_count(),b.bit_count())>=2: result.add(min(a,b))
    return frozenset(result)


def primal(n,quartets):
    g={i:set() for i in range(n)}
    for scope,_ in quartets:
        labels=[p.bit_length()-1 for p in bits(scope)]
        for a,b in combinations(labels,2):
            g[a].add(b); g[b].add(a)
    return g


def minfill(g):
    """Return (bag,children) rooted by the elimination order."""
    g={v:set(nei) for v,nei in g.items()}
    order=[]; nbr={}
    while g:
        def key(v):
            return sum(b not in g[a] for a,b in combinations(g[v],2)),len(g[v]),v
        v=min(g,key=key); children=list(g[v]); nbr[v]=children; order.append(v)
        for a,b in combinations(children,2): g[a].add(b); g[b].add(a)
        for a in children: g[a].remove(v)
        del g[v]
    pos={v:i for i,v in enumerate(order)}
    descendants={v:[] for v in order}
    roots=[]
    for v in order:
        bag={v,*nbr[v]}
        node=(bag,descendants[v])
        if nbr[v]: descendants[min(nbr[v],key=pos.get)].append(node)
        else: roots.append(node)
    return set(),roots


def components(g,vertices):
    todo=set(vertices)
    while todo:
        seed=todo.pop(); block={seed}; stack=[seed]
        while stack:
            for y in g[stack.pop()] & todo:
                todo.remove(y); block.add(y); stack.append(y)
        yield block


def small_cut(g,U,L,R,forbidden,limit):
    """Unit vertex cut via capped integral augmenting paths, protecting L,R."""
    from collections import defaultdict,deque
    if limit<0: return None
    src=(-1,0); sink=(-1,1)
    cap=defaultdict(dict)
    def edge(a,b,c):
        cap[a][b]=c; cap[b].setdefault(a,0)
    active=U-forbidden
    for v in active:
        edge((v,0),(v,1),limit+1 if v in L|R else 1)
        if v in L: edge(src,(v,0),limit+1)
        if v in R: edge((v,1),sink,limit+1)
        for y in g[v]&active: edge((v,1),(y,0),limit+1)
    for _ in range(limit+1):
        parent={src:None}; queue=deque([src])
        while queue and sink not in parent:
            a=queue.popleft()
            for b,c in cap[a].items():
                if c and b not in parent: parent[b]=a; queue.append(b)
        if sink not in parent:
            return {v for v in active if (v,0) in parent and (v,1) not in parent}
        v=sink
        while v!=src:
            u=parent[v]; cap[u][v]-=1;cap[v][u]+=1;v=u
    return None


def bounded_decomposition(g,W):
    """Return width <=4W or certify treewidth > W-1."""
    from itertools import product
    def rec(U,B):
        if len(U)<=3*W+1: return U,[]
        Z=B|set(sorted(U-B)[:3*W+1-len(B)])
        order=sorted(Z)
        for assignment in product(range(3),repeat=len(order)):
            L,R,D=({v for v,j in zip(order,assignment) if j==side} for side in range(3))
            if not L or not R or max(len(L),len(R))>2*W or len(D)>W: continue
            cut=small_cut(g,U,L,R,D,W-len(D))
            if cut is None: continue
            S=D|cut; A=set(); C=set()
            for block in components(g,U-S):
                (C if block&R else A).update(block)
            assert L<=A and R<=C
            a=rec(A|S,(Z&A)|S); b=rec(C|S,(Z&C)|S)
            if a is None or b is None: return None
            return Z|S,[a,b]
        return None
    return rec(set(g),set())


def largest_bag(node):
    bag,children=node
    return max([len(bag)]+[largest_bag(c) for c in children])


def run(profile,witness=False):
    labels=sorted({a for t in profile for a in taxa(t)})
    ids={a:i for i,a in enumerate(labels)}
    edited=[parse(tree,ids) for tree in profile]
    quartets=set().union(*(rep_quartets(t) for t in edited))
    g=primal(len(labels),quartets)
    decomp=minfill(g)
    delta=max((len(nb) for tree in edited for nb in tree.values()),default=1)
    W=max(1,delta*(len(edited)+1))
    if largest_bag(decomp)>4*W+1:
        decomp=bounded_decomposition(g,W)
        if decomp is None: return False,None
    # Each scope is a clique. Enumerate bag four-sets to assign it once.
    remaining={}
    for scope,side in quartets: remaining.setdefault(scope,set()).add(side)
    def assign(node):
        vertices,children=node
        bag=sum(1<<v for v in vertices) | ((1<<len(labels)) if witness else 0)
        local=set()
        for labels4 in combinations(vertices,4):
            scope=sum(1<<i for i in labels4)
            local.update((scope,side) for side in remaining.pop(scope,()))
        return bag,local,[assign(child) for child in children]
    root=assign(decomp)
    if remaining: raise AssertionError('uncovered quartet')
    def table(node,separator):
        bag,local,children=node
        messages=[(bag&child[0],table(child,bag&child[0])) for child in children]
        result={}
        for tree in topologies(bag):
            if any(not any((c&scope) in (side,scope^side) for c in tree)
                   for scope,side in local): continue
            if all(restrict(tree,S) in allowed for S,allowed in messages):
                result[restrict(tree,separator)]=(tree,messages) if witness else True
        return result
    accepted=table(root,0)
    if not accepted or not witness: return bool(accepted),None
    anchor=1<<len(labels)
    triples=set()
    def collect(node,entry):
        bag,_,children=node
        shape,messages=entry
        for a,b,c in combinations(bits(bag^anchor),3):
            q=a|b|c|anchor
            (s,)=restrict(shape,q)
            close=(q^s) if s&anchor else s
            triples.add((close,(q^anchor)^close))
        for child,(S,allowed) in zip(children,messages):
            collect(child,allowed[restrict(shape,S)])
    collect(root,accepted[frozenset()])
    def build(mask):
        if mask.bit_count()==1: return labels[mask.bit_length()-1]
        graph={v:set() for v in bits(mask)}
        for close,out in triples:
            if ((close|out)&mask)==(close|out):
                a,b=bits(close);graph[a].add(b);graph[b].add(a)
        blocks=list(components(graph,set(graph)))
        if len(blocks)<2: raise AssertionError('inconsistent recovered bag trees')
        return [build(sum(block)) for block in blocks]
    if not labels: return True,None
    rooted=build(anchor-1)
    if isinstance(rooted,list) and len(rooted)==2 and len(labels)>=3:
        left,right=rooted
        rooted=left+[right] if isinstance(left,list) else right+[left]
    return True,rooted


def compatible(profile):
    return run(profile)[0]


if __name__=='__main__':
    import argparse,json,sys
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile',help='JSON file containing the list of unrooted trees')
    parser.add_argument('--witness',action='store_true',help='construct a displaying supertree')
    args=parser.parse_args()
    if args.profile=='-': profile=json.load(sys.stdin)
    else:
        with open(args.profile,encoding='utf-8') as f: profile=json.load(f)
    ok,result=run(profile,args.witness)
    answer={'compatible':ok}
    if args.witness and ok: answer['supertree']=result
    print(json.dumps(answer))
