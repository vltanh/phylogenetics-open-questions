"""Single-label extensions of a fixed binary level-one core and their joint displays."""
from collections import defaultdict
from itertools import combinations
from restrict import graph, canonical


def geometry(term):
    """The stem is an extra edge above the root. Paths run only through ordinary forks."""
    root, adj, labels = graph(term)
    edges = {(-1,root)} | {(a,b) for a in adj for b in adj[a]}
    around = defaultdict(set)
    for e in edges:
        for v in e:
            around[v].add(e)

    def visit(start,skip):
        seen = {start}
        todo = list(seen)
        while todo:
            v = todo.pop()
            for e in around[v] - {skip}:
                for w in set(e) - seen:
                    seen.add(w)
                    todo.append(w)
        return seen

    bridges = {e for e in edges if e[1] not in visit(e[0],e)}
    # A new side exit or fork can be placed on any edge.
    requests = {('leaf',e): set() for e in edges}
    for e in bridges:
        for kind in ('side','bottom'):
            requests[kind,e] = set()
    for e,f in combinations(sorted(bridges),2):
        for start in e:
            todo = [(start,e,())]
            while todo:
                v,prev,turns = todo.pop()
                here = around[v] - {prev}
                if len(here)!=2 or not here<=bridges:
                    continue
                for h in here:
                    marks = turns + (v,)
                    if h==f:
                        assert ('cross',e,f) not in requests
                        requests['cross',e,f] = set(marks)
                    else:
                        w, = set(h)-{v}
                        todo.append((w,h,marks))
    return (root,adj,labels),bridges,requests


def conflict(x,y,requests):
    if x==y or 'leaf' in (x[0],y[0]):
        return False
    if x[0]==y[0]=='cross':
        return bool(requests[x] & requests[y])
    if x[0]=='cross':
        return set(y[1])<=requests[x]
    if y[0]=='cross':
        return set(x[1])<=requests[y]
    return False


def minimum(geo,requests):
    """The requests iterable may contain repeated extensions."""
    (_,adj,_),_,marks = geo
    bound = int(sum(map(len,adj.values()))>=len(adj))
    rest = {x for x in requests if x[0]!='leaf'}
    while rest:
        todo = [rest.pop()]
        size = 0
        while todo:
            x = todo.pop()
            size += 1
            more = {y for y in rest if conflict(x,y,marks)}
            rest -= more
            todo.extend(more)
        bound = max(bound,size)
    return bound


def assemble(geo,assignment):
    """Build a binary witness from a mapping from fresh labels to requests."""
    (root,adj,labels),_,marks = geo
    groups = defaultdict(list)
    assert not set(assignment)&set(labels.values())
    for leaf,request in assignment.items():
        assert request in marks
        groups[request].append(leaf)
    arcs = {v:set() for v in adj}
    labels = dict(labels)
    def node(*children):
        v = len(arcs)
        arcs[v] = set(children)
        return v
    changes = defaultdict(list)
    for req,names in groups.items():
        children = []
        for name in names:
            v = node()
            labels[v] = name
            children.append(v)
        while len(children)>1:
            children.append(node(children.pop(),children.pop()))
        target, = children
        if req[0]=='cross':
            bottom = node(target)
            for edge in req[1:]:
                assert len(set(edge)&marks[req])==1
                rank = 0 if edge[0] in marks[req] else 2
                changes[edge].append((rank,'cross',bottom))
        else:
            changes[req[1]].append((1,req[0],target))
    for u,v in [(-1,root)]+[(a,b) for a in adj for b in adj[a]]:
        w = v
        for _,kind,target in sorted(changes[u,v], reverse=True):
            if kind=='bottom':
                r = node(target)
                w = node(r,node(w,r))
            elif kind=='side':
                r = node(w)
                w = node(r,node(target,r))
            else:
                w = node(w,target)
        if u==-1:
            top = w
        else:
            arcs[u].add(w)
    return top,arcs,labels


def index(geo,x):
    """Identify the request by a labelled canonical graph of the extension."""
    out = {}
    for p in geo[2]:
        key = canonical(assemble(geo,{x:p}))
        assert key not in out
        out[key] = p
    return out
