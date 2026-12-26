"""Compare fractional and ordinary revised-simplex basis paths over exact rationals."""
from fractions import Fraction as F
from itertools import combinations

def solve(cols,basis,rhs):
    n=len(rhs)
    a=[[F(cols[j][i]) for j in basis]+[F(rhs[i])] for i in range(n)]
    for i in range(n):
        k=next((k for k in range(i,n) if a[k][i]),None)
        if k is None:raise ValueError('singular')
        a[i],a[k]=a[k],a[i]
        divisor=a[i][i];a[i]=[v/divisor for v in a[i]]
        for j in range(n):
            if i!=j and a[j][i]:
                m=a[j][i];a[j]=[r-m*s for r,s in zip(a[j],a[i])]
    return [row[-1] for row in a]

def inspect(paths,target,dist,U,basis):
    m=len(paths[0]);p=len(paths)
    cols=paths+[tuple(int(i==j) for i in range(m)) for j in range(m)]
    nc=len(cols);q=target
    normalized=list(cols);normalized[q]=(-1,)*m
    rhs=[1]*m
    z=solve(cols,basis,rhs);w=solve(normalized,basis,[-v for v in cols[q]])
    s=z[basis.index(q)]
    assert min(z)>=0 and s>0
    obj=[-v if i!=q else 0 for i,v in enumerate(dist)]+[0]*m
    objective=U+sum(obj[i]*a for i,a in zip(basis,z))
    linear=list(obj);linear[q]=U
    assert all(v==(1/s if i==q else a/s) for i,a,v in zip(basis,z,w))
    assert sum(linear[i]*a for i,a in zip(basis,w))==objective/s
    pivots=[]
    for j in range(nc):
        if j in basis:continue
        d=solve(cols,basis,[-v for v in cols[j]])
        e=solve(normalized,basis,[-v for v in normalized[j]])
        drift=d[basis.index(q)]
        derivative=(s*(obj[j]+sum(obj[i]*v for i,v in zip(basis,d)))-objective*drift)/s**2
        reduced=linear[j]+sum(linear[i]*v for i,v in zip(basis,e))
        assert reduced==s*derivative
        if reduced>=0:continue
        t=min(a/-v for a,v in zip(z,d) if v<0)
        t2=min(a/-v for a,v in zip(w,e) if v<0)
        assert s+t*drift>0 and t2==t/(s+t*drift)
        lb={i for i,v,a in zip(basis,d,z) if v<0 and a+t*v==0}
        ln={i for i,v,a in zip(basis,e,w) if v<0 and a+t2*v==0}
        assert lb==ln and q not in lb
        pivots.append((derivative,j,min(lb),t))
    return pivots

def run():
    faces=moves=zero=0
    scenarios=[(3,[{0},{1},{2}]),(4,[{0},{1},{2},{3}]),(4,[{0},{1},{2},{3},{0,1}])]
    for n,edges in scenarios:
        pairs=list(combinations(range(n),2)); m=len(edges);np=len(pairs)
        paths=[tuple(int((a in e)!=(b in e)) for e in edges) for a,b in pairs]
        cols=paths+[tuple(int(i==j) for i in range(m)) for j in range(m)]
        for q in range(np):
            y=[F(1+((i+2*q)%5)) for i in range(m)]
            d=[sum(z*w for z,w in zip(col,y)) for col in paths];U=sum(y)
            for i in range(len(d)):d[i]-=min(d[i],F((i+q)%3,2))
            for basis in combinations(range(len(cols)),m):
                if q not in basis:continue
                try:v=solve(cols,basis,[1]*m)
                except ValueError:continue
                if min(v)<0 or v[basis.index(q)]<=0:continue
                piv=inspect(paths,q,d,U,basis)
                faces+=1;moves+=len(piv);zero+=sum(t==0 for _,_,_,t in piv)
    print(f'{faces} feasible positive-target bases, {moves} improving entering choices including {zero} degenerate ratio tests.')
if __name__=='__main__':run()
