"""Level orders, integral strip drawings and exact segment intersection tests."""
from functools import cache
from itertools import permutations,product
from random import Random

def point_on(p,a,b):
    return cross(a,b,p)==0 and min(a[0],b[0])<=p[0]<=max(a[0],b[0]) and min(a[1],b[1])<=p[1]<=max(a[1],b[1])

def cross(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def verify(arcs,coords):
    assert len(set(coords.values()))==len(coords)
    for j,(a,b) in enumerate(arcs):
        x,y=coords[a],coords[b]
        assert x[1]<=y[1]
        for c,z in coords.items():
            if c not in (a,b):assert not point_on(z,x,y),(a,b,c)
        for c,d in arcs[:j]:
            if {c,d}&{a,b}:continue
            z,w=coords[c],coords[d]
            assert not (cross(x,y,z)*cross(x,y,w)<0 and cross(z,w,x)*cross(z,w,y)<0)


def track(arcs,levels):
    heights=sorted(set(levels.values()))
    row=[[] for _ in heights]; horiz=[[] for _ in heights];between=[[] for _ in heights[:-1]]
    height={v:heights.index(y) for v,y in levels.items()}
    for v,j in height.items():row[j].append(v)
    for a,b in arcs:
        j,k=height[a],height[b]
        if j==k:horiz[j].append((a,b));continue
        assert j<k
        prev=a
        for h in range(j+1,k):
            v=(a,b,h);row[h].append(v);between[h-1].append((prev,v));prev=v
        between[k-1].append((prev,b))
    avail=[{():None}]
    for j,r in enumerate(row):
        possible={}
        for order in permutations(r):
            pos={v:i for i,v in enumerate(order)}
            if any(abs(pos[a]-pos[b])!=1 for a,b in horiz[j]):continue
            for last in avail[-1]:
                old={v:i for i,v in enumerate(last)}
                edges=between[j-1] if j else []
                if all((old[a]-old[c])*(pos[b]-pos[d])>=0 for a,b in edges for c,d in edges):
                    possible[order]=last;break
        if not possible:return None
        avail.append(possible)
    final=next(iter(avail[-1]));path=[]
    for state in reversed(avail[1:]):path.append(final);final=state[final]
    orders=path[::-1]
    pts={v:(i,heights[j]) for j,r in enumerate(orders) for i,v in enumerate(r)}
    verify([e for layer in horiz+between for e in layer],pts)
    return orders


def crossing_example():
    arcs=[('s','x'),('s','y'),('x','a'),('x','b'),('y','c'),('y','d'),('a','r'),('c','r'),
          ('b','z'),('d','z')]+[(a,a+'L') for a in 'abcdrz']
    bad={v:2 for v in 'abcdrz'}|{'s':0,'x':1,'y':1}|{v+'L':3 for v in 'abcdrz'}
    for tx,ty in [(1,1),(1,2),(2,1)]:
        tied=dict(bad,s=0,x=tx,y=ty)
        tied.update({v:3 for v in 'abcdrz'})
        tied.update({v+'L':4 for v in 'abcdrz'})
        assert track(arcs,tied) is None
        for first,last in [('bdz','acr'),('acr','bdz')]:
            for ends in product((4,5,6), repeat=3):
                clock={'s':0,'x':tx,'y':ty}
                clock.update({v:3 for v in first})
                clock.update({v:5 for v in last})
                clock.update(dict(zip((v+'L' for v in first),ends)))
                clock.update({v+'L':7 for v in last})
                assert bool(track(arcs,clock))==all(t<5 for t in ends)
    print('165 level-two clocks checked against independent permutation recognition')
    good={'s':(6,0),'x':(3,1),'y':(9,1),'a':(2,4),'b':(4,2),'c':(10,4),'d':(8,2),
          'r':(6,4),'z':(6,2)}
    good|={v+'L':(good[v][0],good[v][1]+1) for v in 'abcdrz'}
    verify(arcs,good)
    assert track(arcs,{v:c[1] for v,c in good.items()}) is not None


@cache
def allocations(n,k):
    if k==1:return [(n,)] if n>0 else []
    return [(a,*tail) for a in range(1,n) for tail in allocations(n-a,k-1)]

@cache
def shapes(n):
    if n==1:return [('leaf',)]
    out=[]
    for i in range(1,n):
        out.extend(('fork',a,b) for a,b in product(shapes(i),shapes(n-i)))
    for a in range(1,n):
        for b in range(1,n-a):
            for parts in allocations(n,a+b+1):
                for sub in product(*(shapes(k) for k in parts)):
                    out.append(('gall',a,b,*sub))
    return out


def build(tree):
    arcs=[];xs={};index=0;column=0;groups=[]
    def new():
        nonlocal index
        v=index;index+=1;return v
    def grow(t):
        nonlocal column
        s=new()
        if t[0]=='leaf':
            column+=4;xs[s]=column;return s
        if t[0]=='fork':
            u=grow(t[1]);xs[s]=column+1;v=grow(t[2]);arcs.extend([(s,u),(s,v)]);return s
        _,a,b,*sub=t
        left=[new() for _ in range(a)];right=[new() for _ in range(b)];r=new()
        for spine in (left,right):arcs.extend(zip([s]+spine,spine+[r]))
        groups.append((left[-1],r,right[-1]))
        for v,child in zip(left,sub[:a]):
            c=grow(child);xs[v]=column+1;arcs.append((v,c))
        c=grow(sub[a]);xs[s]=xs[r]=xs[c];arcs.append((r,c))
        for v,child in zip(reversed(right),sub[a+1:]):
            start=column; c=grow(child);xs[v]=start+2;arcs.append((v,c))
        return s
    grow(tree);return arcs,xs,groups


def test_shapes():
    rng=Random(866);total=0
    for n in range(1,8):
        for t in shapes(n):
            arcs,xs,groups=build(t)
            if not groups:continue
            reps={v:v for v in xs}
            for v,r,w in groups:reps[v]=reps[w]=r
            pred={u:set() for u in reps.values()}
            for a,b in arcs:
                if reps[a]!=reps[b]:pred[reps[b]].add(reps[a])
            for mode in range(3):
                d={}
                while len(d)<len(pred):
                    ready=[v for v,p in pred.items() if v not in d and p<=d.keys()]
                    assert ready
                    for v in ready:
                        base=max((d[w] for w in pred[v]),default=-1)
                        d[v]=base+(1 if mode==0 else rng.randint(1,5))
                pts={v:(x,d[reps[v]]) for v,x in xs.items()}
                verify(arcs,pts)
                if n<=4:assert track(arcs,{v:y for v,(_,y) in pts.items()}) is not None
                total+=1
    print(total,'integral straight-line gall drawings over systematic block shapes and three compatible timings')


if __name__=='__main__':
    crossing_example();test_shapes()
