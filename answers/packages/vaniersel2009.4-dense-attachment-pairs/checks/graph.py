"""Small rooted DAGs and profile-preserving cleanup for the reconstruction."""
from collections import defaultdict
from dataclasses import dataclass
from itertools import product


@dataclass
class Graph:
    root: int
    edges: tuple
    labels: dict  # real taxon -> vertex

    def vertices(self):
        return {self.root}|{v for e in self.edges for v in e}

    def maps(self):
        parents=defaultdict(list)
        kids=defaultdict(list)
        for u,v in self.edges:
            parents[v].append(u)
            kids[u].append(v)
        return parents,kids


def tree(shape,stem=False):
    edges=[]
    leaves={}
    total=0
    def build(sub):
        nonlocal total
        v=total
        total+=1
        if isinstance(sub,tuple):
            for child in sub:
                edges.append((v,build(child)))
        elif sub is not None:
            leaves[sub]=v
        return v
    root=build(shape)
    if stem:
        edges.append((total,root))
        root=total
    return Graph(root,tuple(edges),leaves)


def graft(g,i,j,clade):
    """Place a single reticulation and either a tree, one taxon or a dummy tip."""
    edges=list(g.edges)
    count=max(g.vertices())+1
    a,b,r=count,count+1,count+2
    u,v=edges[i]
    if i==j:
        edges[i]=(u,a)
        edges.extend([(a,b),(b,v)])
    else:
        u2,v2=edges[j]
        edges[i]=(u,a)
        edges[j]=(u2,b)
        edges.extend([(a,v),(b,v2)])
    t=tree(clade)
    shift=count+3
    edges.extend([(a,r),(b,r),(r,shift+t.root)])
    edges.extend((u+shift,v+shift) for u,v in t.edges)
    labels=dict(g.labels)
    labels.update((x,v+shift) for x,v in t.labels.items())
    return Graph(g.root,tuple(edges),labels)


def blocks(g):
    adj=defaultdict(set)
    for u,v in g.edges:
        adj[u].add(v)
        adj[v].add(u)
    seen={}
    bridges=set()
    def visit(u,parent):
        seen[u]=len(seen)
        low=seen[u]
        for v in adj[u]:
            if v==parent:
                continue
            if v in seen:
                low=min(low,seen[v])
            else:
                back=visit(v,u)
                if back>seen[u]:
                    bridges.add(frozenset((u,v)))
                low=min(low,back)
        return low
    visit(g.root,None)
    free=g.vertices()
    while free:
        u=free.pop()
        group={u}
        todo=[u]
        while todo:
            u=todo.pop()
            for v in adj[u]&free:
                if frozenset((u,v)) not in bridges:
                    free.remove(v)
                    group.add(v)
                    todo.append(v)
        if len(group)>1:
            yield group


def tidy(g):
    if not g.labels:
        raise ValueError("a result needs at least one actual leaf")
    edges=set(g.edges)
    root=g.root
    leaves=set(g.labels.values())
    while True:
        net=Graph(root,tuple(sorted(edges)),g.labels)
        parents,children=net.maps()
        live=set(leaves)
        todo=list(leaves)
        while todo:
            v=todo.pop()
            for u in parents[v]:
                if u not in live:
                    live.add(u)
                    todo.append(u)
        keep={(u,v) for u,v in edges if v in live}
        if keep!=edges:
            edges=keep
            continue
        if len(children[root])==1:
            child,=children[root]
            edges.remove((root,child))
            root=child
            continue
        v=next((u for u in live if len(parents[u])==len(children[u])==1),None)
        if v is not None:
            a,=parents[v]
            b,=children[v]
            edges.remove((a,v))
            edges.remove((v,b))
            edges.add((a,b))
            continue
        for block in blocks(net):
            exits=[v for u,v in edges if u in block and v not in block]
            if len(exits)>=3:
                continue
            top=next(u for u in block if u==root or any(p not in block for p in parents[u]))
            edges={(u,v) for u,v in edges if u not in block}
            edges.update((top,x) for x in exits)
            break
        else:
            return net


def substitute(g,child):
    labels={}
    edges=list(g.edges)
    next_id=max(g.vertices())+1
    for x,v in g.labels.items():
        h=child[x]
        rel={u:(v if u==h.root else next_id+u) for u in h.vertices()}
        next_id+=max(h.vertices())+1
        edges.extend((rel[a],rel[b]) for a,b in h.edges)
        labels.update((t,rel[u]) for t,u in h.labels.items())
    return Graph(g.root,tuple(edges),labels)


def full_display(g):
    """Independent profile checker by switching all reticulations and computing LCAs."""
    from itertools import combinations
    parents,kids=g.maps()
    keys=tuple(parents)
    answer=set()
    for chosen in product(*(parents[v] for v in keys)):
        up=dict(zip(keys,chosen))
        paths={}
        for x,v in g.labels.items():
            path={v}
            while v!=g.root:
                v=up[v]
                path.add(v)
            paths[x]=path
        for q in combinations(sorted(paths),3):
            for i,c in enumerate(q):
                a,b=sorted((q[(i+1)%3],q[(i+2)%3]))
                if (paths[a]&paths[b])-paths[c]:
                    answer.add((a,b,c))
    return answer
