from itertools import product, permutations, combinations
# Fixed r=10. Labels: ('v',), ('h',i), ('l',i,b), ('c',j,k).
def lower(C,u,v):
    if u==v:return 0
    if u[0]>v[0]:u,v=v,u
    a,b=u[0],v[0]
    if (a,b)==('c','c'):return 2 if u[1]==v[1] else 0
    if (a,b)==('c','h') or (a,b)==('c','v'):return 0
    if (a,b)==('c','l'):return 7 if any(k!=u[2] and C[u[1]][k]==v[1:] for k in range(3)) else 9
    if (a,b)==('h','h'):return 2
    if (a,b)==('h','l'):return 6 if u[1]==v[1] else 10
    if (a,b)==('h','v'):return 1
    if (a,b)==('l','l'):return 20 if u[1]==v[1] else 18
    if (a,b)==('l','v'):return 7
    raise AssertionError((u,v))
def point(C,bad,piv,u):
    if u[0]=='v':return None,0
    if u[0]=='h':return (u[1],bad[u[1]]),1
    if u[0]=='l':return u[1:],11 if u[2]==bad[u[1]] else 9
    j,k=u[1:];p=piv[j]
    return (None,0) if k==p else (C[j][next(t for t in range(3) if t!=k and t!=p)],2)
def dist(x,y):
    return abs(x[1]-y[1]) if x[0]==y[0] else x[1]+y[1]
def check(C,bad,piv):
    n=len(bad)
    V=[('v',)]+[('h',i) for i in range(n)]+[('l',i,b) for i in range(n) for b in (0,1)]+[('c',j,k) for j in range(len(C)) for k in range(3)]
    for u,v in combinations(V,2):
        L=lower(C,u,v);d=dist(point(C,bad,piv,u),point(C,bad,piv,v))
        assert L<=d<=L+4,(C,bad,piv,u,v,L,d)
        assert 0<=L<=20
    return len(V)*(len(V)-1)//2
clauses=list(tuple(zip(order,bits)) for order in permutations(range(3)) for bits in product((0,1),repeat=3))
cases=pairs=0
for bad in product((0,1),repeat=3):
    opts=[(c,p) for c in clauses for p in range(3) if c[p][1]!=bad[c[p][0]]]
    for (c,p),(d,q) in product(opts,repeat=2):
        pairs+=check([c,d],bad,[p,q]);cases+=1
for bad in product((0,1),repeat=6):
    for overlap in range(4):
        C=[tuple((i,1-bad[i]) for i in range(3)),tuple((i,bad[i] if i%2 else 1-bad[i]) for i in range(3-overlap,6-overlap))]
        for p,q in product(range(3),repeat=2):
            if all(C[j][k][1]!=bad[C[j][k][0]] for j,k in enumerate([p,q])):
                pairs+=check(C,bad,[p,q]);cases+=1
assert (cases,pairs)==(42624,5322240)
print(f'{cases} assignments/pivot layouts, {pairs} pair bounds checked')
