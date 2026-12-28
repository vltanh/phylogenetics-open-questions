"""Encode a known tight signature, then independently decode its four-colour port messages."""
from collections import Counter,defaultdict
from markers import deletion_forest,hull,maps


def specimen(root,arcs,taxa,images):
    forest=deletion_forest(root,arcs,taxa)
    anchors={}
    for block in forest:
        label=('block',tuple(sorted(block)))
        actual=hull(images[0],block)
        assert all(hull(im,block)==actual for im in images)
        anchors.update((v,label) for v in actual)
    physical={v:anchors.get(v,v) for v in maps(root,arcs)[0]}
    edges={e:(physical[e[0]],physical[e[1]]) for e in arcs if physical[e[0]]!=physical[e[1]]}
    uses={e:frozenset(i for i,im in enumerate(images) if e in im) for e in edges}
    blocks=set(anchors.values())
    local=[]
    traversal={}
    names={a:a for a in blocks}
    for i in range(len(images)):
        ins,outs=defaultdict(list),defaultdict(list)
        for e,(u,v) in edges.items():
            if i in uses[e]:
                outs[u].append(e)
                ins[v].append(e)
        splits=sorted((v for v in outs if v not in blocks and len(outs[v])==2),key=repr)
        translated={v:(i,j) for j,v in enumerate(splits)}
        for v,name in translated.items():
            names.setdefault(v,name)
        stop=blocks|set(splits)
        def token(v):
            return v if v in blocks else translated[v]
        ports=set()
        for e,(u,v) in edges.items():
            if i not in uses[e]:
                continue
            while u not in stop:
                a,=ins[u]
                u=edges[a][0]
            while v not in stop:
                a,=outs[v]
                v=edges[a][1]
            port=(token(u),token(v))
            traversal[i,e]=port
            ports.add(port)
        local.append(ports)
    description=defaultdict(list)
    expected=Counter()
    for e,(u,v) in edges.items():
        colours=uses[e]
        if u in blocks:
            owner=min(colours)
            assert traversal[owner,e][0]==u
        else:
            owner=names[u][0]
            assert owner in colours and traversal[owner,e][0]==names[u]
        description[names[v]].append((colours,owner,u in blocks))
        expected[names[u],names[v],colours]+=1
    return blocks,local,description,expected


def decode(blocks,local,description):
    """Only individual input trees, block labels and constant-size guesses are available."""
    parents=[{v:u for u,v in tree} for tree in local]
    child=[defaultdict(set) for _ in local]
    for i,tree in enumerate(local):
        for u,v in tree:
            child[i][u].add((u,v))
    waiting=defaultdict(list)
    remaining=blocks|set(description)
    assembled=Counter()
    while remaining:
        for v in sorted(remaining,key=repr):
            stubs=waiting[v]
            seen=defaultdict(list)
            for end,S,ports in stubs:
                for i in S:
                    seen[i].append(ports[i])
            above={}
            if v in blocks:
                if any(set(seen[i])!=child[i][v] for i in range(len(local))):
                    continue
                for i in range(len(local)):
                    assert len(seen[i])==len(child[i][v])
                    if v in parents[i]:
                        above[i]=(parents[i][v],v)
            else:
                if len(stubs)<2:
                    continue
                assert len(stubs)==2 and set(seen[v[0]])==child[v[0]][v]
                for i,ps in seen.items():
                    if len(ps)==1:
                        above[i]=ps[0]
                    else:
                        a,b=ps
                        assert a[0]==b[0] and a!=b
                        above[i]=(parents[i][a[0]],a[0])
            used=set()
            for S,owner,isblock in description.get(v,[]):
                assert used.isdisjoint(S) and owner in S
                used.update(S)
                source=above[owner][0]
                assert (source in blocks)==isblock
                waiting[source].append((v,S,{i:above[i] for i in S}))
                assembled[source,v,S]+=1
            assert used==set(above)
            remaining.remove(v)
            break
        else:
            raise AssertionError('unresolved ports')
    return assembled
