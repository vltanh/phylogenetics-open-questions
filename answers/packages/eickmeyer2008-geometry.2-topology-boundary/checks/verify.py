"""Independent geometry and exact-radius checks. Run from the package root."""
from fractions import Fraction as F
from itertools import combinations
from nj_boundary import Geometry, merge, nj_tree, block_radius, boundary_sq, final_sq, dot, anytime_sq, schedule_sq


def split_data(geom,splits):
    return tuple(sum(weight for side,weight in splits if (i in side)!=(j in side))
                 for i,j in geom.edges)


def literal_nj(data,n):
    D={(i,j):F(x) for (i,j),x in zip(combinations(range(n),2),data)}
    def d(a,b): return D[tuple(sorted((a,b)))] if a!=b else F(0)
    groups={i:1<<i for i in range(n)}
    new=n
    result=set()
    while len(groups)>3:
        m=len(groups)
        row={a:sum(d(a,c) for c in groups) for a in groups}
        a,b=min(combinations(groups,2),key=lambda p:(m-2)*d(*p)-row[p[0]]-row[p[1]])
        mask=groups.pop(a)|groups.pop(b)
        result.add(min(mask,((1<<n)-1)^mask))
        for c in groups: D[c,new]=(d(a,c)+d(b,c)-d(a,b))/2
        groups[new]=mask
        new+=1
    return result


def verify_exact():
    for n,branches in [(4,[({0,1},1)]),(5,[({0,1},1),({2,3},2)])]:
        geom=Geometry(n)
        data=split_data(geom,branches)
        assert literal_nj(data,n)==nj_tree(geom,data)
        val,a=boundary_sq(geom,data)
        ref,b=boundary_sq(geom,data,full=True)
        assert val==ref
        for budget in (0,1,2,5):
            lo,hi,_=anytime_sq(geom,data,budget)
            assert lo<=val<=hi
        assert anytime_sq(geom,data)[:2]==(val,val)
        if n==4: assert val==1
        print(f'{n} tips: squared radius {val}, first-bad cones {a}, full wrong cones {b}')


def verify_blocks():
    for n in (6,8):
        g=Geometry(n)
        b=n-4
        groups=[{2*i,2*i+1} for i in range(b)]
        stages=[tuple(g.start[i] for i in sorted(z)) for z in groups]
        sub=set(range(2*b//2)) if n==8 else {0,1,4}
        data=split_data(g,[(s,100) for s in groups]+[(sub,1)])
        target=nj_tree(g,data)
        assert literal_nj(data,n)==target
        forms=g.forms(g.start)
        ordered=sorted(dot(q,data) for q in forms.values())
        assert ordered[0]==ordered[1]
        state=g.start
        for p in stages: state=merge(state,p)
        final_split=next(s for s in target if any(
                min(sum(1<<j for j in range(n) if a[j] or b[j]),
                    ((1<<n)-1)^sum(1<<j for j in range(n) if a[j] or b[j]))==s
                for a,b in combinations(state,2)))
        for k in range(3):
            # Positive tree metrics plus fixed rational off-tree perturbations.
            x=tuple(F(v)+F(((idx*5+k*3)%7)-3,50)*k for idx,v in enumerate(data))
            eps=F(1,7)
            lower,upper=block_radius(g,g.start,stages,x,eps)
            exact,_=block_radius(g,g.start,stages,x,eps,exhaustive=True)
            assert 0<lower<=exact<=upper<=(1+eps)*lower
            end=final_sq(g,state,x,final_split)
            assert end>0
            assert schedule_sq(g,x,eps)==(end,end)
            assert schedule_sq(g,data,eps,singletons=True)[0]==0
            print(f'{n} tips, input {k}: block squared radius {exact}, '
                  f'bracket [{lower}, {upper}], final {end}')


def verify_nonuniform_block():
    geom=Geometry(12)
    groups=[{0,1},{2,3},{4,5},{6,7},{8},{9},{10},{11}]
    state=geom.start
    for group in groups[:4]:
        state=merge(state,[geom.start[i] for i in sorted(group)])
    nodes={frozenset(i for i,v in enumerate(a) if v):a for a in state}
    plan=[(0,1),(2,4),(5,6),(3,7)]
    batch=[(nodes[frozenset(groups[i])],nodes[frozenset(groups[j])]) for i,j in plan]
    data=split_data(geom,[(groups[i]|groups[j],70+i) for i,j in plan])
    exact,_=block_radius(geom,state,batch,data,exhaustive=True)
    for eps in (F(1),F(7,10),F(1,11)):
        lo,hi=block_radius(geom,state,batch,data,eps)
        assert 0<lo<=exact<=hi<=(1+eps)*lo
        print(f'nonuniform block, epsilon {eps}: [{lo}, {hi}], exact {exact}')


if __name__=='__main__':
    verify_exact()
    verify_blocks()
    verify_nonuniform_block()
