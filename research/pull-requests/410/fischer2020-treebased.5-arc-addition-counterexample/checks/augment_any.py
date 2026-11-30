"""Construct a tree-based extension of any finite rooted acyclic network.

This checker/constructor uses only Python's standard library. Input vertices
may be arbitrary hashable values; they are relabelled to consecutive integers.
The returned list records actual, sequential subdivision-plus-arc operations.
"""
from collections import deque
from family import family

def topological(vertices,edges):
    successors={v:[] for v in vertices}; indeg={v:0 for v in vertices}
    for u,v in edges:successors[u].append(v);indeg[v]+=1
    todo=deque(v for v in vertices if indeg[v]==0);result=[]
    while todo:
        u=todo.popleft();result.append(u)
        for v in successors[u]:
            indeg[v]-=1
            if indeg[v]==0:todo.append(v)
    if len(result)!=len(vertices):raise ValueError('Input contains a directed cycle')
    return result

def construct(vertices,edges):
    vertices=list(vertices); numbering={v:i for i,v in enumerate(vertices)}
    original={(numbering[u],numbering[v]) for u,v in edges};V=len(vertices)
    outgoing={v:[] for v in range(V)};incoming={v:[] for v in range(V)}
    for u,v in original:outgoing[u].append(v);incoming[v].append(u)
    roots=[v for v in range(V) if not incoming[v]]
    if len(roots)!=1:raise ValueError('Input must have one root')
    leaves=[v for v in range(V) if not outgoing[v]]
    internal=[v for v in topological(range(V),original) if outgoing[v]]
    if not internal:raise ValueError('The root must have positive outdegree')
    edges=set(original); support=set(); additions=[];nextid=V
    # Each old edge remembers the arc currently immediately above its old head.
    last_segment={(u,v):(u,v) for u,v in original}
    first_segment={(u,v):(u,v) for u,v in original}
    def addition(source,target,source_origin=None,target_origin=None):
        nonlocal nextid
        assert source!=target and source in edges and target in edges
        u,v=source;p,q=target;s,h=nextid,nextid+1;nextid+=2
        edges.remove(source);edges.remove(target)
        edges.update({(u,s),(s,v),(p,h),(h,q),(s,h)})
        if source_origin is not None:
            if first_segment[source_origin]==source:first_segment[source_origin]=(u,s)
            if last_segment[source_origin]==source:last_segment[source_origin]=(s,v)
        if target_origin is not None:
            if first_segment[target_origin]==target:first_segment[target_origin]=(p,h)
            if last_segment[target_origin]==target:last_segment[target_origin]=(h,q)
        additions.append({'source':source,'target':target,'tail':s,'head':h})
        return s,h
    chain=[internal[0]]
    for u,v in zip(internal,internal[1:]):
        if (u,v) in original:
            assert (u,v) in edges
            chain.append(v)
        else:
            e=(u,outgoing[u][0]);f=(incoming[v][0],v)
            # No source edge was previously a head edge: that would require
            # a gap at its later endpoint to have been processed first.
            s,h=addition(first_segment[e],last_segment[f],e,f)
            chain.extend([s,h,v])
    support.update(zip(chain,chain[1:]))
    last=internal[-1]; primary=outgoing[last][0]
    assert primary in leaves
    spine_parent=last
    for y in leaves:
        if y==primary:continue
        f=(incoming[y][0],y)
        s,h=addition((spine_parent,primary),last_segment[f],None,f)
        support.update({(spine_parent,s),(s,h),(h,y)})
        spine_parent=s
    support.add((spine_parent,primary))
    return {'original_vertices':V,'original_edges':original,'numbering':numbering,
            'vertices':nextid,'edges':edges,'support':support,'additions':additions,
            'root':roots[0],'leaves':set(leaves)}

def verify(result):
    V=result['vertices'];E=result['edges'];T=result['support']
    assert T<=E and len(T)==V-1
    topo=topological(range(V),E)
    indeg=[0]*V;outdeg=[0]*V
    for u,v in T:indeg[v]+=1;outdeg[u]+=1
    assert [v for v in range(V) if indeg[v]==0]==[result['root']]
    assert all(d<=1 for d in indeg)
    assert {v for v in range(V) if outdeg[v]==0}==result['leaves']
    assert len(result['additions'])<=result['original_vertices']-2
    # Replay the operations, including additions on previously subdivided arcs.
    E2=set(result['original_edges']);nv=result['original_vertices']
    for op in result['additions']:
        (u,v),(p,q)=op['source'],op['target'];s,h=op['tail'],op['head']
        assert (u,v)!=(p,q) and (u,v) in E2 and (p,q) in E2
        assert (s,h)==(nv,nv+1);nv+=2
        E2-={(u,v),(p,q)};E2|={(u,s),(s,v),(p,h),(h,q),(s,h)}
        topological(range(nv),E2)
    assert E2==E and nv==V
    return True

if __name__=='__main__':
    count=0
    for m in range(1,11):
        for n in range(1,6):
            G=family(m,n);verify(construct(G,G.edges));count+=1
    original_figure14={(1,2),(1,3),(2,4),(2,5),(3,5),(3,6),
                       (4,6),(4,7),(5,7),(6,8),(7,8),(8,9)}
    verify(construct(range(1,10),original_figure14));count+=1
    print(f'PASS general augmentation on {count} non-tree-based network instances')
