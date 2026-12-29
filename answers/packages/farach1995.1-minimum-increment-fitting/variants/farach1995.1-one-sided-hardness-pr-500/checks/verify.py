#!/usr/bin/env python3
"""Independent exact witness check on a family of finite instances, not a proof."""
from itertools import combinations, product

def lower(a, b, clauses):
    if a == b:
        return 0
    order = {"v": 0, "h": 1, "l": 2, "c": 3}
    if order[a[0]] > order[b[0]]:
        a,b=b,a
    t,s=a[0],b[0]
    if t == "v":
        return 7 if s == "l" else 0
    if t == "h":
        if s == "h": return 2
        if s == "l": return 6 if a[1] == b[1] else 10
        return 0
    if t == "l":
        if s == "l": return 20 if a[1] == b[1] else 18
        return 7 if any(j != b[2] and lit == a[1:] for j,lit in enumerate(clauses[b[1]])) else 9
    return 2 if a[1] == b[1] else 0

def check(assignment, clauses):
    loc={("v",):(None,0)}
    for i,v in enumerate(assignment):
        loc[("h",i)]=((i,1-v),1)
        for b in (0,1): loc[("l",i,b)]=((i,b),9 if b == v else 11)
    for c,clause in enumerate(clauses):
        k=next(j for j,(i,b) in enumerate(clause) if assignment[i] == b)
        for j in range(3):
            loc[("c",c,j)]=(None,0) if j == k else (clause[next(z for z in range(3) if z not in (j,k))],2)
    for a,b in combinations(loc,2):
        (u,x),(v,y)=loc[a],loc[b]
        d=abs(x-y) if u == v else x+y
        m=lower(a,b,clauses)
        assert m <= d <= m+4, (assignment,clauses,a,b,m,d)
    return len(loc)*(len(loc)-1)//2

if __name__ == "__main__":
    total=0
    for a in product((0,1), repeat=4):
        clauses=[tuple(zip(ids,bits)) for ids in combinations(range(4),3)
                 for bits in product((0,1),repeat=3)
                 if any(a[i] == b for i,b in zip(ids,bits))]
        total+=check(a,clauses)
    print("Exact witness inequalities checked:",total)
