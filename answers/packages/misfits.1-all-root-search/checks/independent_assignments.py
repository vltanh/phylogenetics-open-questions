"""Direct ancestral-state enumeration; no dynamic program is used for the optima."""
from itertools import product

def fitch(tree,labels,u,parent):
    if u<4:return 0,{labels[u]}
    child=[fitch(tree,labels,v,u) for v in tree[u] if v!=parent]
    assert len(child)==2
    (a,A),(b,B)=child
    return (a+b,A&B) if A&B else (a+b+1,A|B)

def adjacency(edges):
    d={u:[] for u in range(7)}
    for a,b in edges:d[a].append(b);d[b].append(a)
    return d

cases=0
for a,b,c,d in [(0,1,2,3),(0,2,1,3),(0,3,1,2)]:
    base=[(a,4),(b,4),(4,5),(c,5),(d,5)]
    for labels in product(range(4),repeat=4):
        unrooted=min(sum((labels+states)[u]!=(labels+states)[v] for u,v in base)
                     for states in product(range(4),repeat=2))
        costs=[]
        for edge in base:
            u,v=edge
            split=[e for e in base if e!=edge]+[(u,6),(v,6)]
            exact=min(sum((labels+states)[x]!=(labels+states)[y] for x,y in split)
                      +(states[2]!=0) for states in product(range(4),repeat=3))
            score,allowed=fitch(adjacency(split),labels,6,-1)
            assert score==unrooted
            assert exact==unrooted+(0 not in allowed)
            costs.append(exact);cases+=1
        assert max(costs)-min(costs)<=1
        assert min(costs)==unrooted+(0 not in labels)
    if (a,b)==(0,1):
        witness=[]
        for labels in [(0,1,1,1),(1,0,1,1)]:
            cc=[]
            for edge in base:
                u,v=edge;split=[e for e in base if e!=edge]+[(u,6),(v,6)]
                cc.append(min(sum((labels+s)[x]!=(labels+s)[y] for x,y in split)+(s[2]!=0)
                              for s in product(range(4),repeat=3)))
            witness.append(cc)
        assert sum(min(x) for x in witness)==2
        assert min(sum(x[i] for x in witness) for i in range(5))==3
        print('Common-root witness costs:',witness)
print(f'Independent direct audit: {cases} rooted4-state quartet cases (245760 ancestral-state assignments), root invariance, 0/1 correction, sensitivity, and common-root obstruction passed.')
