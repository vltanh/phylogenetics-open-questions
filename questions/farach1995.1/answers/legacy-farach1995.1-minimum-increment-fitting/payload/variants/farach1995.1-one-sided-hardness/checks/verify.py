"""Exact finite checks of the paper's completeness table; no solver required."""
from itertools import combinations, product

def matrix(a, b, clauses):
    if a == b: return 0
    if a[0] > b[0]: return matrix(b, a, clauses)
    A, B = a[0], b[0]
    if A == 'c':
        j,k = a[1:]
        if B == 'c': return 2 if j == b[1] else 0
        if B == 'h' or B == 'v': return 0
        return 7 if b[1:] in [l for s,l in enumerate(clauses[j]) if s != k] else 9
    if A == 'h':
        if B == 'h': return 2
        if B == 'v': return 0
        return 6 if a[1] == b[1] else 10
    if A == 'v': return 7
    return 20 if a[1] == b[1] else 18

def witness(n, clauses, false):
    p = {('v',): (None,0)}
    for i in range(n):
        p['h',i] = ((i,false[i]),1)
        for b in (0,1): p['x',i,b] = ((i,b),11 if b==false[i] else 9)
    for j,L in enumerate(clauses):
        s = next(k for k,(i,b) in enumerate(L) if b != false[i])
        for k in range(3):
            p['c',j,k] = (None,0) if k==s else (L[next(l for l in range(3) if l not in (k,s))],2)
    return p

def dist(p,q):
    a,x=p; b,y=q
    return abs(x-y) if a==b else x+y

def check(n, clauses, false):
    if not all(any(b != false[i] for i,b in L) for L in clauses): return 0
    p=witness(n,clauses,false)
    cnt=0
    for a,b in combinations(p,2):
        m=matrix(a,b,clauses); d=dist(p[a],p[b])
        assert m<=d<=m+4,(a,b,m,d,clauses,false)
        cnt+=1
    return cnt

def main():
    count=0
    for n in (3,4):
        clauses=[tuple(zip(v,s)) for v in combinations(range(n),3) for s in product((0,1),repeat=3)]
        for false in product((0,1),repeat=n):
            for L in clauses:
                count+=check(n,[L],false)
                for R in clauses: count+=check(n,[L,R],false)
    print('Exact pair-interval checks:',count)
if __name__=='__main__': main()
