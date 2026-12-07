"""Path vectors and the multiplicity lift after a reduced support realization."""
from collections import defaultdict, deque


def path_vectors(edges, labels):
    """Return one tuple per vertex of a DAG with these distinct labelled sinks."""
    vertices=set(labels)
    children=defaultdict(set)
    parents=defaultdict(set)
    for u,v in edges:
        if v in children[u]:
            raise ValueError('duplicate arc')
        vertices.update((u,v))
        children[u].add(v)
        parents[v].add(u)
    if len(set(labels))!=len(labels) or set(labels)!={v for v in vertices if not children[v]}:
        raise ValueError('label every sink exactly once')
    vectors={v:tuple(int(i==j) for j in range(len(labels))) for i,v in enumerate(labels)}
    todo=deque(labels)
    remaining={v:len(children[v]) for v in vertices}
    while todo:
        v=todo.popleft()
        for u in parents[v]:
            remaining[u]-=1
            if not remaining[u]:
                vectors[u]=tuple(sum(vectors[w][i] for w in children[u]) for i in range(len(labels)))
                todo.append(u)
    if set(vectors)!=vertices:
        raise ValueError('a DAG is required')
    return vectors


def lift(edges, labels, multiplicities):
    """Expand a reduced realizing tree-child DAG using multiplicities keyed by vector."""
    edges=list(edges)
    vectors=path_vectors(edges,labels)
    if len(set(vectors.values()))!=len(vectors) or set(multiplicities)!=set(vectors.values()):
        raise ValueError('a reduced DAG on precisely this vector support is required')
    if any(type(m)!=int or m<1 for m in multiplicities.values()):
        raise ValueError('multiplicities must be positive integers')
    arcs=[]
    chains={}
    start=0
    for v,vector in vectors.items():
        end=start+multiplicities[vector]-1
        chains[v]=(start,end)
        arcs.extend((i,i+1) for i in range(start,end))
        start=end+1
    arcs.extend((chains[u][1],chains[v][0]) for u,v in edges)
    return arcs,[chains[v][1] for v in labels]
