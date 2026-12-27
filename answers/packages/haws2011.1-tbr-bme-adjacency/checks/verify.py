#!/usr/bin/env python3
"""Independent exact graph checks. No floating point and no third-party packages."""
from fractions import Fraction as Q
from itertools import combinations
from collections import deque
import json
from pathlib import Path


def all_trees(n):
    ts=[((0,-1),(1,-1),(2,-1))]
    for k in range(3,n):
        out=[]
        for t in ts:
            for ei,(x,y) in enumerate(t):
                z=-k+1
                out.append(t[:ei]+t[ei+1:]+((x,z),(y,z),(k,z)))
        ts=out
    return ts


def adjacency(edges):
    adj={}
    for x,y in edges:
        adj.setdefault(x,[]).append(y)
        adj.setdefault(y,[]).append(x)
    return adj


def distances(edges,start):
    adj=adjacency(edges);ds={start:0};todo=[start]
    for x in todo:
        for y in adj[x]:
            if y not in ds:ds[y]=ds[x]+1;todo.append(y)
    return ds


def weights(edges,leaves):
    ans={}
    for i in leaves:
        ds=distances(edges,i)
        for j in leaves:
            if i<j:ans[i,j]=Q(1,2**(ds[j]-1))
    return ans


def split_displayed(edges,A,leaves):
    A=set(A);B=set(leaves)-A
    for edge in edges:
        cut=[e for e in edges if e!=edge]
        adj=adjacency(cut);start=edge[0];seen={start};todo=[start]
        for x in todo:
            for y in adj.get(x,[]):
                if y not in seen:seen.add(y);todo.append(y)
        side=seen.intersection(leaves)
        if side==A or side==B:return True
    return False


def rooted_variants(edges,leaves,offset):
    # Component old vertices relabelled to disjoint negative ranges.
    translate={x:offset+x for x in adjacency(edges) if x<0}
    es=[(translate.get(x,x),translate.get(y,y)) for x,y in edges]
    variants=[]
    for ei,(x,y) in enumerate(es):
        root=offset-100
        rs=es[:ei]+es[ei+1:]+[(x,root),(y,root)]
        ds=distances(rs,root)
        p={i:Q(1,2**ds[i]) for i in leaves}
        assert sum(p.values())==1
        variants.append((rs,root,p))
    return variants


def glue_graph(left,right):
    return left[0]+right[0]+[(left[1],right[1])]


def corr(x,A,B,i,j,p0,p1,q0,q1):
    cross=x[min(i,j),max(i,j)]
    row=sum(x[min(i,b),max(i,b)] for b in B)
    col=sum(x[min(a,j),max(a,j)] for a in A)
    return (p0-p1)*(q0-q1)*(4*cross-2*(q0+q1)*row-2*(p0+p1)*col)


def rooted_pair_tree(shape,leafmap,root_start=-1):
    edges=[];counter=[root_start]
    def build(t):
        if isinstance(t,int):return leafmap[t]
        x=counter[0];counter[0]-=1
        for s in t:edges.append((x,build(s)))
        return x
    root=build(shape)
    ds=distances(edges,root)
    return edges,root,{a:Q(1,2**ds[a]) for a in leafmap.values()}


def main():
    splitchecks=0;gluechecks=0;rerootpairs=0;correlationchecks=0
    for n in range(4,9):
        ts=all_trees(n)
        assert len(ts)=={4:3,5:15,6:105,7:945,8:10395}[n]
        for t in ts:
            w=weights(t,range(n))
            assert all(sum(v for pair,v in w.items() if i in pair)==1 for i in range(n))
            for k in range(2,n//2+1):
                A=set(range(k));B=set(range(k,n))
                cut=sum(w[min(a,b),max(a,b)] for a in A for b in B)
                assert cut>=1
                assert (cut==1)==split_displayed(t,A,set(range(n)))
                splitchecks+=1
    for a,b in [(3,3),(3,4),(3,5),(4,4)]:
        A=list(range(a));B=list(range(a,a+b))
        for baseA in all_trees(a):
            VA=rooted_variants(baseA,A,-1000)
            for x,y in combinations(VA,2):
                assert x[2]!=y[2]
                rerootpairs+=1
            for baseB0 in all_trees(b):
                baseB=[(x+a if x>=0 else x,y+a if y>=0 else y) for x,y in baseB0]
                VB=rooted_variants(baseB,B,-2000)
                for x in VA:
                    for y in VB:
                        W=weights(glue_graph(x,y),A+B)
                        for i in A:
                            assert sum(W[min(i,j),max(i,j)] for j in B)==x[2][i]
                        for j in B:
                            assert sum(W[min(i,j),max(i,j)] for i in A)==y[2][j]
                        for i in A:
                            for j in B:assert W[i,j]==x[2][i]*y[2][j]
                        for C,R in [(A,x),(B,y)]:
                            component=weights(R[0]+[(R[1],a+b+7)],C+[a+b+7])
                            for i,j in combinations(C,2):assert W[i,j]==component[i,j]
                        gluechecks+=1
                for x0,x1 in combinations(VA,2):
                    i=next(i for i in A if x0[2][i]!=x1[2][i])
                    for y0,y1 in combinations(VB,2):
                        j=next(j for j in B if y0[2][j]!=y1[2][j])
                        ws=[weights(glue_graph(x,y),A+B) for x,y in [(x0,y0),(x0,y1),(x1,y0),(x1,y1)]]
                        p0,p1=x0[2][i],x1[2][i];q0,q1=y0[2][j],y1[2][j]
                        vals=[corr(w,A,B,i,j,p0,p1,q0,q1) for w in ws]
                        gap=2*(p0-p1)**2*(q0-q1)**2
                        assert vals[0]==vals[3]
                        assert vals[0]-vals[1]==gap>0
                        assert vals[0]-vals[2]==gap
                        # Coordinate determinant for affine rank three.
                        m=[[1,x[2][i],y[2][j],x[2][i]*y[2][j]] for x,y in [(x0,y0),(x0,y1),(x1,y0),(x1,y1)]]
                        # Direct 4x4 determinant with exact permutation expansion.
                        import itertools
                        determinant=Q(0)
                        for perm in itertools.permutations(range(4)):
                            sign=(-1)**sum(perm[r]>perm[s] for r in range(4) for s in range(r+1,4))
                            z=Q(sign)
                            for r in range(4):z*=m[r][perm[r]]
                            determinant+=z
                        assert determinant!=0
                        correlationchecks+=1
    # Sharp obstruction: two balanced rooted four-leaf trees have identical
    # profiles, although their internal BME coordinates differ.
    A=[0,1,2,3];B=[4,5,6]
    x0=rooted_pair_tree(((0,1),(2,3)),dict(enumerate(A)),-1000)
    x1=rooted_pair_tree(((0,2),(1,3)),dict(enumerate(A)),-1100)
    y0=rooted_pair_tree((0,(1,2)),dict(enumerate(B)),-2000)
    y1=rooted_pair_tree((1,(0,2)),dict(enumerate(B)),-2100)
    assert x0[2]==x1[2]
    ws=[weights(glue_graph(x,y),A+B) for x,y in [(x0,y0),(x0,y1),(x1,y0),(x1,y1)]]
    assert len({tuple(w.items()) for w in ws})==4
    for e in ws[0]:assert ws[0][e]+ws[3][e]==ws[1][e]+ws[2][e]
    result=dict(split_checks=splitchecks,graph_gluing_checks=gluechecks,
                root_profile_pair_checks=rerootpairs,correlation_and_affine_rank_checks=correlationchecks,
                sharp_parallelogram_examples=1)
    print(json.dumps(result,indent=2))
    return result

if __name__=='__main__':main()
