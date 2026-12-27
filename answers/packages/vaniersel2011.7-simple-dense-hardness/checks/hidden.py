"""Recover hidden source trees, then solve their prime dense positive-triplet instance."""
from itertools import combinations
from reduce import hybrid, leaves, node, shared_proper, triplets

def build(X,rows):
    if len(X)==1:
        return next(iter(X))
    adj={x:set() for x in X}
    for a,b,_ in rows:
        adj[a].add(b)
        adj[b].add(a)
    left=set(X)
    parts=[]
    while left:
        root=left.pop()
        component={root}
        stack=[root]
        while stack:
            new=adj[stack.pop()] & left
            left-=new
            stack.extend(new)
            component.update(new)
        parts.append(component)
    # A consistent full singly resolved table forces a unique binary tree.
    if len(parts)!=2:
        return None
    children=[build(S,[t for t in rows if set(t)<=S]) for S in parts]
    return None if None in children else node(*children)

def recover(X,rows):
    """Return two full source trees whose union is the given profile, or None."""
    if len(X)<3:
        raise ValueError("at least three explicit taxa are required")
    cells={frozenset(t):[] for t in combinations(X,3)}
    for a,b,c in set(rows):
        if a>=b or frozenset((a,b,c)) not in cells:
            raise ValueError("need distinct taxa and sorted cherry endpoints")
        cells[frozenset((a,b,c))].append((a,b,c))
    if any(len(cell) not in (1,2) for cell in cells.values()):
        return None
    fixed=[v[0] for v in cells.values() if len(v)==1]
    amb=[v for v in cells.values() if len(v)==2]
    for mask in range(1<<max(0,len(amb)-1)):
        one,two=list(fixed),list(fixed)
        for i,(a,b) in enumerate(amb):
            if mask>>i&1:
                a,b=b,a
            one.append(a)
            two.append(b)
        A=build(X,one)
        if A is not None:
            B=build(X,two)
            if B is not None:
                return A,B
    return None

def simple_optimum(X,rows):
    pair=recover(X,rows)
    if pair is None:
        raise ValueError("the input is not the union of two binary profiles")
    a,b=pair
    if shared_proper(a,b):
        raise ValueError("the positive table has a nontrivial common cluster")
    return hybrid(a,b),pair
