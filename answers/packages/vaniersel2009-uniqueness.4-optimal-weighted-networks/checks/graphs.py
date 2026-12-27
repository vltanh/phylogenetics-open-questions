"""Materialize certificates and compare labelled graphs independently of generator encodings."""
from itertools import combinations,permutations,product


def materialize(network,taxa):
    names=tuple(sorted(taxa))
    arcs=[]
    next_id=len(names)
    def fresh():
        nonlocal next_id
        v=next_id
        next_id+=1
        return v
    def build(t):
        if t[0]=="leaf":
            return names.index(t[1])
        if t[0]=="fork":
            v=fresh()
            arcs.extend((v,build(child)) for child in t[1:])
            return v
        _,g,parts=t
        vertices=[fresh() for u in g.types]
        for (a,b),sequence in zip(g.arcs,parts):
            prev=vertices[a]
            for child in sequence:
                branch=fresh()
                arcs.extend([(prev,branch),(branch,build(child))])
                prev=branch
            arcs.append((prev,vertices[b]))
        for i,v in enumerate(g.sinks):
            child,=parts[i+len(g.arcs)]
            arcs.append((vertices[v],build(child)))
        return vertices[0]
    root=build(network)
    return root,tuple(arcs)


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


def invariant(n,root,arcs):
    """Canonicalize by directed colour refinement and exhaustive residual permutations."""
    nodes={root}|{v for e in arcs for v in e}
    parents={v:[] for v in nodes}; children={v:[] for v in nodes}
    for a,b in arcs:
        parents[b].append(a);children[a].append(b)
    colour={v:v if v<n else n+int(v==root) for v in nodes}
    while True:
        sig={v:(colour[v],tuple(sorted(colour[x] for x in parents[v])),
                tuple(sorted(colour[x] for x in children[v]))) for v in nodes}
        names={s:i for i,s in enumerate(sorted(set(sig.values())))}
        new={v:names[sig[v]] for v in nodes}
        if len(set(colour.values()))==len(set(new.values())):
            colour=new
            break
        colour=new
    classes=[tuple(v for v in nodes if colour[v]==c) for c in sorted(set(colour.values()))]
    result=None
    for groups in product(*(permutations(group) for group in classes)):
        linear=[v for group in groups for v in group]
        index={v:i for i,v in enumerate(linear)}
        key=(tuple(index[i] for i in range(n)),index[root],
             tuple(sorted((index[a],index[b]) for a,b in arcs)))
        if result is None or key<result:
            result=key
    return result
