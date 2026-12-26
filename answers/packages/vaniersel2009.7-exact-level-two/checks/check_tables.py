"""Check the five inherited coefficient tables by explicit complete switchings."""
from itertools import combinations,product
from replay import data

cores={
 'L1': [(0,1),(0,1)],
 'L2a': [(0,1),(0,2),(1,2),(1,3),(2,3)],
 'L2b': [(0,1),(0,3),(1,2),(1,4),(2,3),(2,4)],
 'L2c': [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4)],
 'L2d': [(0,1),(0,3),(1,2),(1,2),(2,3)],
}


def switches(E,sinks,positions):
    last=max(v for e in E for v in e)+1
    parents={i:[] for i in range(last)}
    tips=[None]*3
    for s,(a,b) in enumerate(E):
        for i,at in enumerate(positions):
            if at==s:
                parents[last]=[a]
                a=last;last+=1
                parents[last]=[a]
                tips[i]=last;last+=1
        parents[b].append(a)
    for i,s in enumerate(positions):
        if s>=len(E):
            parents[last]=[sinks[s-len(E)]]
            tips[i]=last;last+=1
    retics=[x for x,p in parents.items() if len(p)==2]
    resolved=set()
    for incoming in product(*(parents[x] for x in retics)):
        prev={x:p[0] for x,p in parents.items() if p}
        prev.update(zip(retics,incoming))
        clades={}
        for i,v in enumerate(tips):
            while True:
                clades.setdefault(v,set()).add(i)
                if v not in prev:break
                v=prev[v]
        cherries={tuple(sorted(C)) for C in clades.values() if len(C)==2}
        assert len(cherries)==1
        resolved.update(cherries)
    return len(resolved)-1


if __name__=='__main__':
    count=0
    for g in data():
        E=cores[g['name']]
        F=sorted({b for a,b in E}-{a for a,b in E})
        assert (len(E),len(F))==(g['edge_sides'],g['sink_sides'])
        m=len(E)+len(F)
        q={(a,b,c):value for a,b,c,value in g['three']}
        assert len(q)==len(list(combinations(range(m),3)))
        for key in combinations(range(m),3):
            assert q[key]==switches(E,F,key)
            count+=1
        for i,j in product(range(m),repeat=2):
            val=0 if i>=len(E) or i==j else switches(E,F,[i,i,j])
            assert val==g['two'][i][j]
            count+=1
    print(f'All {count} two-side and three-side coefficients verified on five generator shapes.')
