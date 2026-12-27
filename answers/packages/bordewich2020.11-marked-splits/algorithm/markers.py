"""Construct a tight marked witness from compact coloured images (planted common root)."""
from itertools import product


def maps(root, arcs):
    nodes={root}|{v for a in arcs for v in a}
    parents={v:set() for v in nodes}
    child={v:set() for v in nodes}
    for u,v in arcs:
        parents[v].add(u)
        child[u].add(v)
    return parents,child


def prune(root,arcs,taxa):
    parents,_=maps(root,arcs)
    keep=set()
    for x in taxa:
        v=x
        while v!=root:
            p,=parents[v]
            keep.add((p,v))
            v=p
    return frozenset(keep)


def spanning(root,arcs,image):
    old,_=maps(root,image)
    parents,_=maps(root,arcs)
    return {(min(old.get(v) or ps),v) for v,ps in parents.items() if v!=root}


def switchings(root,arcs,taxa):
    ps,_=maps(root,arcs)
    nodes=sorted(ps.keys()-{root})
    for choices in product(*(sorted(ps[v]) for v in nodes)):
        yield prune(root,set(zip(choices,nodes)),taxa)


def invisible(root,arcs,images):
    _,child=maps(root,arcs)
    return {v for v,cs in child.items() if len(cs)==2 and
            not any(all((v,w) in image for w in cs) for image in images)}


def mark(root,arcs,taxa,images):
    _,child=maps(root,arcs)
    if frozenset().union(*images)!=arcs:
        raise ValueError('every original arc must be used')
    hidden = sorted(invisible(root, arcs, images))
    occupied = set(child)
    positions = {}
    next_index = 0
    for v in hidden:
        while True:
            u, z = f'probe-node-{next_index}', f'probe-{next_index}'
            next_index += 1
            if u not in occupied and z not in occupied:
                break
        occupied.update((u, z))
        positions[v] = min(child[v]), u, z
    markers={z for _,_,z in positions.values()}
    all_arcs=set(arcs)
    for v,(w,u,z) in positions.items():
        all_arcs.remove((v,w))
        all_arcs.update([(v,u),(u,w),(u,z)])
    extended=[]
    for image in images:
        edges=spanning(root,arcs,image)
        for v,(w,u,z) in positions.items():
            if (v,w) in edges:
                edges.remove((v,w))
                edges.add((u,w))
            edges.update([(v,u),(u,z)])
        extended.append(prune(root,edges,taxa|markers))
    return frozenset(all_arcs),markers,extended,positions


def deletion_forest(root,arcs,taxa):
    parents,_=maps(root,arcs)
    components={}
    for x in taxa|{root}:
        v=x
        while len(parents[v])==1:
            v,=parents[v]
        components.setdefault(v,set()).add(x)
    return frozenset(frozenset(c) for c in components.values())


def hull(image,block):
    parent={v:u for u,v in image}
    def ancestors(v):
        seq=[v]
        while v in parent:
            v=parent[v]
            seq.append(v)
        return seq
    paths=[ancestors(x) for x in block]
    lca=next(v for v in paths[0] if all(v in path for path in paths))
    return {v for path in paths for v in path[:path.index(lca)+1]}


def codes(root,image,taxa):
    _,child=maps(root,image)
    out=set()
    def visit(v):
        d=frozenset((v,)) if v in taxa else frozenset().union(*(visit(w) for w in child[v]))
        if 1<len(d)<len(taxa):
            out.add(d)
        return d
    assert visit(root)==taxa
    return frozenset(out)


def linear_extensions(points,predecessors,width):
    """Enumerate schedules of the attachment poset; each step has at most width options."""
    if not points:
        yield ()
        return
    ready=sorted(v for v in points if points.isdisjoint(predecessors[v]))
    if len(ready)>width:
        return
    for v in ready:
        for tail in linear_extensions(points-{v},predecessors,width):
            yield (v,)+tail
