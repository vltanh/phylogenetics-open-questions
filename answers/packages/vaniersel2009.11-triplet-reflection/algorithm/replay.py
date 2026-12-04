"""Decode reverse construction words and independently read their full switched trees."""
from itertools import product,combinations


def graph(n,history):
    active = list(range(n))
    arcs = []
    for v,(kind,i,j) in enumerate(history,start=n):
        if kind=="join":
            arcs.extend([(v,active[i]),(v,active[j])])
            active = [w for h,w in enumerate(active) if h not in (i,j)]+[v]
        else:
            arcs.append((v,active[i]))
            active = [w for h,w in enumerate(active) if h!=i]+[v,v]
    if len(active)!=1:
        raise ValueError("word has not ended at a single root")
    return active[0],arcs


def profile_from_graph(n,root,arcs):
    parents = {}
    for a,b in arcs:
        parents.setdefault(b,[]).append(a)
    keys = tuple(parents)
    result = {q:set() for q in combinations(range(n),3)}
    for choice in product(*(parents[v] for v in keys)):
        up = dict(zip(keys,choice))
        paths = []
        for x in range(n):
            seen = {x}
            while x!=root:
                x=up[x]
                seen.add(x)
            paths.append(seen)
        for q in result:
            for i in range(3):
                x=q[i]
                if (paths[q[(i+1)%3]] & paths[q[(i+2)%3]])-paths[x]:
                    result[q].add(x)
    return result


def simplify(n,root,arcs):
    """Coalesce parallel arcs, suppress unary nodes and normalize one/two-exit blobs."""
    arcs=set(arcs)
    while True:
        nodes = {root}|{v for e in arcs for v in e}
        children = {v:{b for a,b in arcs if a==v} for v in nodes}
        parent = {v:{a for a,b in arcs if b==v} for v in nodes}
        unary = next((v for v in nodes if v>=n and len(children[v])==1
                      and len(parent[v])<=1),None)
        if unary is not None:
            child,=children[unary]
            arcs={e for e in arcs if unary not in e}
            arcs.update((a,child) for a in parent[unary])
            if unary==root:
                root=child
            continue
        adj={v:children[v]|parent[v] for v in nodes}
        def reach(src,ban,links):
            seen={src}; todo=[src]
            while todo:
                u=todo.pop()
                for v in links[u]-seen:
                    if (u,v)!=ban and (v,u)!=ban:
                        seen.add(v)
                        todo.append(v)
            return seen
        cyc={v:set() for v in nodes}
        for a,b in arcs:
            if b in reach(a,(a,b),adj):
                cyc[a].add(b);cyc[b].add(a)
        seen=set()
        for v in nodes:
            if v in seen or not cyc[v]:
                continue
            blob=reach(v,None,cyc)
            seen.update(blob)
            exits=[b for a,b in arcs if a in blob and b not in blob]
            if len(exits)>2:
                continue
            above=[a for a,b in arcs if a not in blob and b in blob]
            assert len(exits) in (1,2) and len(above)<=1
            arcs={e for e in arcs if not (set(e)&blob)}
            graft=exits[0]
            if len(exits)==2:
                graft=max(nodes)+1
                arcs.update((graft,b) for b in exits)
            if above:
                arcs.add((above[0],graft))
            else:
                root=graft
            break
        else:
            return root,sorted(arcs)
