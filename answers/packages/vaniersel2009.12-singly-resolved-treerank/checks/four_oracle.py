"""Independent four-leaf oracle by degree-constrained DAG generation.

Every reduced blob has at least three exits, so two distinct blobs require at
least five leaves. Thus every four-leaf level-two witness has total rank at most two.
"""
from itertools import combinations,permutations,product



def admissible(root,edges):
    verts = {v for e in edges for v in e}
    adj = {v:set() for v in verts}
    for u,v in edges:
        adj[u].add(v)
        adj[v].add(u)
    seen = {}
    bridges = set()
    def visit(u,parent):
        seen[u] = len(seen)
        low = seen[u]
        for v in adj[u]:
            if v==parent:
                continue
            if v in seen:
                low = min(low,seen[v])
            else:
                back = visit(v,u)
                if back>seen[u]:
                    bridges.add(frozenset((u,v)))
                low = min(low,back)
        return low
    visit(root,None)
    remaining = set(verts)
    while remaining:
        stack = [remaining.pop()]
        comp = set(stack)
        while stack:
            u = stack.pop()
            for v in adj[u] & remaining:
                if frozenset((u,v)) not in bridges:
                    comp.add(v)
                    remaining.remove(v)
                    stack.append(v)
        if len(comp)>1 and sum(u in comp and v not in comp for u,v in edges)<3:
            return False
    return True


def switched_mask(n,root,arcs):
    parents={}
    for a,b in arcs:
        parents.setdefault(b,[]).append(a)
    keys=tuple(parents)
    mask=0
    for chosen in product(*(parents[v] for v in keys)):
        up=dict(zip(keys,chosen))
        paths=[]
        for x in range(n):
            seen={x}
            while x!=root:
                x=up[x]
                seen.add(x)
            paths.append(seen)
        for i,q in enumerate(combinations(range(n),3)):
            for j,x in enumerate(q):
                if (paths[q[(j+1)%3]] & paths[q[(j+2)%3]])-paths[x]:
                    mask |= 1 << (3*i+j)
    return mask



def four_profiles():
    n = 4
    masks = {}
    for r in range(3):
        internal = n-1+2*r
        root = n
        available = [2]
        edges = []
        def visit(tree,retics):
            if not tree and not retics:
                donors = [i+n for i,remaining in enumerate(available) for _ in range(remaining)]
                test = edges + list(zip(donors,range(n)))
                if not admissible(root,test):
                    return
                for order in set(permutations(donors)):
                    m = switched_mask(n,root,edges+list(zip(order,range(n))))
                    masks[m] = min(r,masks.get(m,r))
                return
            v = n+len(available)
            for needed,out,nt,nr in ((1,2,tree-1,retics),(2,1,tree,retics-1)):
                if min(nt,nr)<0:
                    continue
                for par in combinations([i for i,c in enumerate(available) if c],needed):
                    for i in par:
                        available[i] -= 1
                        edges.append((n+i,v))
                    available.append(out)
                    visit(nt,nr)
                    available.pop()
                    for i in par:
                        edges.pop()
                        available[i] += 1
        visit(internal-1-r,r)
    return masks
