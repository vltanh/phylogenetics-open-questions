from itertools import combinations, product

def trees(n):
    if n == 3:
        yield {(0,-1),(1,-1),(2,-1)}
    else:
        for T in trees(n-1):
            v = 2-n
            for a,b in T:
                yield (T-{(a,b)}) | {(a,v),(b,v),(n-1,v)}

def adj(T):
    A={}
    for a,b in T:
        A.setdefault(a,[]).append(b); A.setdefault(b,[]).append(a)
    return A

def score(A, x):
    def f(v,p):
        if v>=0: return 1<<x[v],0
        kids=[f(w,v) for w in A[v] if w!=p]
        S,k=kids[0]
        for R,j in kids[1:]:
            k+=j
            if S&R: S&=R
            else: S|=R; k+=1
        return S,k
    v=A[0][0]
    S,k=f(v,0)
    return k+int(not(S&(1<<x[0])))

def splits(A,n):
    def side(v,p):
        return frozenset([v]) if v>=0 else frozenset().union(*(side(w,v) for w in A[v] if w!=p))
    U=frozenset(range(n))
    return frozenset(frozenset([s,U-s]) for a in A for b in A[a] if a<b for s in [side(a,b)])

if __name__=='__main__':
    total=0
    for n in range(4,7):
        count=0
        for T in trees(n):
            A=adj(T); sp=splits(A,n)
            pairs=list(combinations(range(n),2))
            for i,j in pairs:
                def swap(v): return j if v==i else i if v==j else v
                assert (splits(adj({(swap(a),swap(b)) for a,b in T}),n)==sp)==(A[i]==A[j])
            for x in product(range(2),repeat=n):
                p=score(A,x)
                for i,j in pairs:
                    y=list(x); y[i],y[j]=y[j],y[i]
                    assert abs(score(A,y)-p)<=2*(x[i]!=x[j]); total+=1
            count+=1
        print(n,count)
    print('swap tests:',total)
