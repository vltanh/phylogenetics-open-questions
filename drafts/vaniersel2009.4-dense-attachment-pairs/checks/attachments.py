"""Score all simultaneous two-parent attachments of one leaf on a fixed-rank scaffold."""
from collections import defaultdict
from itertools import product
from graph import Graph


def with_markers(g):
    edges=[]
    n=max(g.vertices())+1
    markers={}
    for i,(u,v) in enumerate(g.edges):
        w=n+2*i
        markers[w+1]=i
        edges.extend(((u,w),(w,v),(w,w+1)))
    return Graph(g.root,tuple(edges),g.labels),markers


def forest_order(net,markers):
    """Concatenate DFS orders of the trees left by cutting every reticulation input."""
    parents,kids=net.maps()
    retics={v for v,p in parents.items() if len(p)>1}
    order=[]
    def visit(v):
        if v in markers:
            order.append(markers[v])
        for w in kids[v]:
            if w not in retics:
                visit(w)
    for root in [net.root]+sorted(retics):
        visit(root)
    assert len(order)==len(set(order))==len(markers)
    return order


def branch_intervals(net,markers,order):
    parents,kids=net.maps()
    choice=[(v,p) for v,p in parents.items() if len(p)>1]
    real={v:x for x,v in net.labels.items()}
    index={arc:i for i,arc in enumerate(order)}
    for selected in product(*(p for v,p in choice)):
        keep=dict(zip((v for v,p in choice),selected))
        branches={}
        def visit(v):
            taxa=[real[v]] if v in real else []
            span=[(index[markers[v]],index[markers[v]]+1)] if v in markers else []
            for c in kids[v]:
                if c in keep and keep[c]!=v:
                    continue
                more,childspan=visit(c)
                for x in taxa:
                    for y in more:
                        branches[x,y]=span
                        branches[y,x]=childspan
                span=merge(span+childspan)
                taxa.extend(more)
            return taxa,span
        visit(net.root)
        yield branches


def merge(intervals):
    result=[]
    for lo,hi in sorted(v for v in intervals if v is not None):
        if result and lo<=result[-1][1]:
            result[-1]=(result[-1][0],max(hi,result[-1][1]))
        else:
            result.append((lo,hi))
    return result


def complement(intervals,n):
    cuts=[]
    start=0
    for lo,hi in intervals:
        if start<lo:
            cuts.append((start,lo))
        start=hi
    if start<n:
        cuts.append((start,n))
    return cuts


def failures(g,x,requests):
    """Return loss[i][j] from requests containing x when its two parents use arcs i,j.

    Each request is (a,b,out,weight). Signed weights sum over unsatisfied requests.
    Repeated arcs are allowed. Ignore all constraints without x here.
    """
    net,marks=with_markers(g)
    order=forest_order(net,marks)
    branch=list(branch_intervals(net,marks,order))
    n=len(order)
    grid=[[0]*(n+1) for _ in range(n+1)]
    for a,b,out,weight in requests:
        if len({a,b,out})!=3 or x not in (a,b,out):
            raise ValueError("expected an observation on the new taxon and two distinct old taxa")
        y,z=([a,b] if x==out else [b if a==x else a,out])
        bad=[(0,n)]
        for tree in branch:
            if x==out:
                reject=merge(tree[y,z]+tree[z,y])
            else:
                reject=complement(tree[y,z],n)
            bad=[(max(lo,a0),min(hi,a1)) for lo,hi in bad for a0,a1 in reject
                 if max(lo,a0)<min(hi,a1)]
        for lo,hi in bad:
            for a0,a1 in bad:
                grid[lo][a0]+=weight
                grid[lo][a1]-=weight
                grid[hi][a0]-=weight
                grid[hi][a1]+=weight
    answer=[[0]*n for _ in range(n)]
    for i,original_i in enumerate(order):
        row=0
        for j,original_j in enumerate(order):
            row+=grid[i][j]
            grid[i][j]=row+(grid[i-1][j] if i else 0)
            answer[original_i][original_j]=grid[i][j]
    return answer
