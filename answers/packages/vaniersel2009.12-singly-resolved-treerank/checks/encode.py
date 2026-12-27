"""Implicit deterministic, value-preserving expansion of prime dense positive triplets."""
from itertools import combinations

def ternary_dot(a,b):
    total=0
    while a and b:
        a,u=divmod(a,3)
        b,v=divmod(b,3)
        total+=u*v
    return total%3

def copies_per_taxon(n):
    size=1
    while size<16*(5*n*n)**2:
        size*=3
    return size

class Expanded:
    def __init__(self,n,cells):
        """Cells map a sorted triple of types to a nonempty set of allowed outgroups."""
        self.n=n
        self.m=copies_per_taxon(n)
        self.variants={t:tuple(sorted(allowed)) for t,allowed in cells.items()}
        if (set(self.variants)!=set(combinations(range(n),3)) or
            any(not v or not set(v)<=set(t) for t,v in self.variants.items())):
            raise ValueError("source table must be dense and well-formed")

    def outgroup(self,labels):
        if len(set(labels))!=3 or not all(0<=v<self.n*self.m for v in labels):
            raise ValueError("expected three distinct valid copy labels")
        labels=sorted(labels)
        group=[divmod(v,self.m) for v in labels]
        (a,i),(b,j),(c,k)=group
        if a==c:
            return labels[0]  # Caterpillar in increasing copy order
        if a==b:
            return labels[2]
        if b==c:
            return labels[0]
        options=self.variants[a,b,c]
        winner=options[ternary_dot(i,j)%len(options)]
        return labels[[a,b,c].index(winner)]

def disjoint_intervals(exits,quota):
    """Greedy thinning on an edge side. Exits contain (type,copy-index) observations."""
    waiting={z for z,_ in exits}
    collected={}
    current={z:[] for z in waiting}
    for index,(z,copy) in enumerate(exits):
        if z not in waiting:
            continue
        current[z].append((index,copy))
        if len(current[z])==quota:
            collected[z]=current[z]
            waiting.remove(z)
            current={v:[] for v in waiting}
    if waiting:
        raise ValueError("insufficient side masses for the supplied quota")
    return collected
