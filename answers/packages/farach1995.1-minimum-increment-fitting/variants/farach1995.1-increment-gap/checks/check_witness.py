"""Exhaustive finite check of explicit YES embeddings; not a proof of soundness."""
from itertools import permutations, product, combinations_with_replacement

def lower(x,y,clauses):
    if x==y: return 0
    if x[0]>y[0]: x,y=y,x
    a,b=x[0],y[0]
    if (a,b)==("H","H"): return 2
    if (a,b)==("H","L"): return 6 if x[1]==y[1] else 10
    if (a,b)==("L","L"): return 20 if x[1]==y[1] else 18
    if (a,b)==("L","R"): return 7
    if (a,b)==("A","L"): return 7 if y[1:] in [q for k,q in enumerate(clauses[x[1]]) if k!=x[2]] else 9
    if (a,b)==("A","A"): return 2 if x[1]==y[1] else 0
    return 0

def check(n):
    total=0
    for f in product(range(2),repeat=n):
        clauses=[tuple(zip(v,b)) for v in permutations(range(n),3)
                 for b in product(range(2),repeat=3)
                 if any(f[i]!=j for i,j in zip(v,b))]
        pos={("R",):(None,0)}
        for i in range(n):
            pos[("H",i)]=((i,f[i]),1)
            for b in range(2):
                pos[("L",i,b)]=((i,b),11 if b==f[i] else 9)
        # Every choice of true pivot is checked: duplicate each clause for each true pivot.
        clauses=[c for c in clauses for p in range(3) if f[c[p][0]]!=c[p][1]]
        seen={}
        for i,c in enumerate(clauses):
            choices=[k for k,(j,b) in enumerate(c) if f[j]!=b]
            p=choices[seen.get(c,0)]
            seen[c]=seen.get(c,0)+1
            for k in range(3):
                pos[("A",i,k)]=(None,0) if k==p else (c[next(l for l in range(3) if l not in (k,p))],2)
        for x,y in combinations_with_replacement(pos,2):
            a,h=pos[x]; b,k=pos[y]
            d=abs(h-k) if a==b else h+k
            l=lower(x,y,clauses)
            assert l<=d<=l+4,(n,f,x,y,l,d)
            total+=1
    return total

if __name__=="__main__":
    for n in (2,3,4):
        print(n,check(n),"pair intervals checked")
