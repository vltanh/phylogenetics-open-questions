"""Exact replay of all 32 level-2a simplicial certificates. Standard library only."""
import gzip
import itertools
import json
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path

HERE=Path(__file__).parent
LOW,HIGH=8312,8400   # lambda endpoints, denominator 10,000


def data():
    return json.loads((HERE/'coefficients.json').read_text())


@lru_cache(None)
def keys(m):
    return tuple(itertools.combinations_with_replacement(range(m),3))


def polynomials(shape,bits):
    m=shape['edge_sides']+shape['sink_sides']
    inside=tuple(int(b) for b in bits)+(1,)*shape['sink_sides']
    distinct={tuple(v[:3]):v[3] for v in shape['three']}
    def tensor(lam):
        vals=[]
        for a,b,c in keys(m):
            if a==c: v=lam*inside[a]
            elif a==b: v=0 if inside[a] else 10000*shape['two'][a][c]
            elif b==c: v=0 if inside[c] else 10000*shape['two'][c][a]
            else: v=10000*distinct[a,b,c]
            vals.append(v-lam)
        return tuple(vals)
    T=[tensor(lam) for lam in [LOW,HIGH]]
    if bits[2:]=='000':
        transfer=(2,2,2,3,4,5)
        lookup={v:i for i,v in enumerate(keys(m))}
        for A in T[:2]:
            T.append(tuple(A[lookup[tuple(sorted(transfer[v] for v in key))]]-x
                           for key,x in zip(keys(m),A)))
    return T


@lru_cache(None)
def drop_indices(m,a):
    keep=[i for i in range(m) if i!=a]
    ids={key:i for i,key in enumerate(keys(m))}
    return tuple(ids[tuple(keep[z] for z in key)] for key in keys(m-1))


@lru_cache(None)
def midpoint_coefficients(m,a,b):
    ids={key:i for i,key in enumerate(keys(m))}
    ret=[]
    for tri in keys(m):
        num=tri.count(a)
        other=[v for v in tri if v!=a]
        ret.append(tuple((comb(num,h)*(2**(3-num)),ids[tuple(sorted(other+[a]*(num-h)+[b]*h))])
                         for h in range(num+1)))
    return tuple(ret)


@lru_cache(None)
def derivative_tests(m,a,b):
    ids={key:i for i,key in enumerate(keys(m))}
    def pos(*q):return ids[tuple(sorted(q))]
    return [(pos(b,i,j),pos(a,i,j)) for i,j in itertools.combinations_with_replacement(range(m),2)]


def verify(m,T,stream,counts):
    step=next(stream)
    counts[step]+=1
    if step=='U':
        assert max(T[0])<=0
        return
    if step=='C':
        assert len(T)==4 and all(min(row)>=0 for row in T[2:])
        return
    a,b=int(next(stream)),int(next(stream))
    assert 0<=a<m and 0<=b<m and a!=b
    if step=='D':
        test=derivative_tests(m,a,b)
        for A in T[:2]:
            assert all(A[i]>=A[j] for i,j in test)
        keep=drop_indices(m,a)
        verify(m-1,[tuple(A[i] for i in keep) for A in T],stream,counts)
        return
    assert step=='S'
    for i,j in [(a,b),(b,a)]:
        coef=midpoint_coefficients(m,i,j)
        # Common factor eight retains exact integer evaluation at an edge midpoint.
        new=[tuple(sum(scale*A[at] for scale,at in row) for row in coef) for A in T]
        verify(m,new,stream,counts)


if __name__=='__main__':
    shape=next(g for g in data() if g['name']=='L2a')
    lines=gzip.decompress((HERE/'subdivision.txt.gz').read_bytes()).decode().splitlines()
    counts=Counter()
    seen=set()
    for line in lines:
        bits,encoded=line.split()
        assert bits not in seen
        seen.add(bits)
        stream=iter(encoded)
        verify(6,polynomials(shape,bits),stream,counts)
        assert next(stream,None) is None
    assert seen=={''.join(b) for b in itertools.product('01',repeat=5)}
    print('32 modes;',sum(counts.values()),'exact nodes;',dict(sorted(counts.items())))
