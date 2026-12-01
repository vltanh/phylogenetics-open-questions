from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import factorial

def row(x, old, a, score, g):
    new = [old[0] - g]
    for i,b in enumerate(x,1):
        new.append(max(old[i]-g,new[-1]-g,old[i-1]+score(b,a)))
    return tuple(new)

def fixed(x, bag, score, g):
    letters=tuple(sorted(set(bag)))
    c=tuple(bag.count(a) for a in letters)
    @lru_cache(None)
    def rec(c,r):
        if not any(c): return Counter({r[-1]:1})
        out=Counter()
        for i,a in enumerate(letters):
            if c[i]:
                d=list(c); d[i]-=1
                for k,v in rec(tuple(d),row(x,r,a,score,g)).items():
                    out[k]+=c[i]*v
        return out
    return rec(c,tuple(-g*i for i in range(len(x)+1)))

def arrangements(bag):
    c=Counter(bag); letters=tuple(sorted(c))
    def go(n):
        if not n:
            yield ()
        else:
            for a in letters:
                if c[a]:
                    c[a]-=1
                    for w in go(n-1): yield (a,)+w
                    c[a]+=1
    yield from go(len(bag))

def both(xbag,ybag,score,g):
    out=Counter(); mult=1
    for v in Counter(xbag).values(): mult*=factorial(v)
    for x in arrangements(xbag):
        for s,n in fixed(x,ybag,score,g).items(): out[s]+=mult*n
    return out

def full_matrix(x,y,score,g):
    m,n=len(x),len(y); D=[[0]*(n+1) for _ in range(m+1)]
    for i in range(m+1): D[i][0]=-g*i
    for j in range(n+1): D[0][j]=-g*j
    for i in range(1,m+1):
        for j in range(1,n+1):
            D[i][j]=max(D[i-1][j]-g,D[i][j-1]-g,D[i-1][j-1]+score(x[i-1],y[j-1]))
    return D[m][n]

def run():
    cases=0
    for m,n in product(range(5),repeat=2):
        for a,b in product(range(m+1),range(n+1)):
            x='A'*a+'B'*(m-a); y='A'*b+'B'*(n-b)
            for score,g in [(lambda a,b:int(a==b),0),(lambda a,b:2 if a==b else -3,1)]:
                got=both(x,y,score,g)
                brute=Counter(full_matrix(u,v,score,g) for u in permutations(x) for v in permutations(y))
                assert got==brute,(x,y,got,brute)
                assert sum(got.values())==factorial(m)*factorial(n)
                cases+=1
    print(f'{cases} exact histogram checks passed')
    print('AABB / AABB LCS:',both('AABB','AABB',lambda a,b:int(a==b),0))
if __name__=='__main__':run()
