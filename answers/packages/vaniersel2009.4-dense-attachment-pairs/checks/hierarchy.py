"""SN-set hierarchy from weak LCA comparisons between unordered pairs."""
from itertools import combinations


def hierarchy(labels,rows):
    labels = tuple(sorted(labels))
    if len(labels)<2:
        return {frozenset(labels):()} if labels else {}
    pairs = list(combinations(labels,2))
    index = {q:i for i,q in enumerate(pairs)}
    def key(x,y):
        return index[min(x,y),max(x,y)]
    vertices = range(len(pairs))
    down = {v:set() for v in vertices}
    up = {v:set() for v in vertices}
    for a,b,c in rows:
        u,v,p=key(a,c),key(b,c),key(a,b)
        down[u].update((v,p))
        down[v].add(u)
        up[v].add(u)
        up[u].add(v)
        up[p].add(u)

    # Strong components of the weak comparison graph, iteratively.
    finished=[]
    seen=set()
    for v in vertices:
        if v in seen:
            continue
        stack=[(v,False)]
        while stack:
            u,done=stack.pop()
            if done:
                finished.append(u)
            elif u not in seen:
                seen.add(u)
                stack.append((u,True))
                stack.extend((t,False) for t in down[u] if t not in seen)
    comp={}
    for v in reversed(finished):
        if v in comp:
            continue
        stack=[v]
        while stack:
            u=stack.pop()
            if u not in comp:
                comp[u]=v
                stack.extend(t for t in up[u] if t not in comp)
    children={v:set() for v in comp.values()}
    clusters={v:set() for v in children}
    for (a,b),i in index.items():
        clusters[comp[i]].update((a,b))
    for u,sub in down.items():
        children[comp[u]].update(comp[v] for v in sub if comp[u]!=comp[v])
    # Kosaraju discovers the quotient vertices in topological order.
    for u in reversed(tuple(dict.fromkeys(comp.values()))):
        for v in children[u]:
            clusters[u].update(clusters[v])
    sets={frozenset(x) for x in clusters.values()} | {frozenset((x,)) for x in labels}
    root=frozenset(labels)
    assert root in sets and len(sets)<=2*len(labels)-1
    result={v:[] for v in sets}
    # In increasing size order, the first containing strict superset is the parent.
    order=sorted(sets,key=lambda x:(len(x),min(x)))
    for i,v in enumerate(order[:-1]):
        par=next(u for u in order[i+1:] if v<=u)
        result[par].append(v)
    return {v:tuple(kids) for v,kids in result.items()}


def as_tree(cluster,h):
    if len(cluster)==1:
        return next(iter(cluster))
    if len(h[cluster])!=2:
        return None
    a,b=(as_tree(u,h) for u in h[cluster])
    return (a,b) if a is not None and b is not None else None


def inside(rows,s):
    return [(a,b,c) for a,b,c in rows if a in s and b in s and c in s]
