from itertools import combinations,product
from random import Random
from reflection import advance,construct_network,initial,masks,reduce_instance,search
from replay import graph,profile_from_graph,simplify


def trees(taxa):
    if len(taxa)==1:
        return [taxa[0]]
    result=[]
    for size in range(1,len(taxa)):
        for a in combinations(taxa,size):
            if taxa[0] not in a:
                continue
            b=tuple(x for x in taxa if x not in a)
            result.extend((u,v) for u in trees(a) for v in trees(b))
    return result


def induced(tree,taxa):
    if isinstance(tree,int):
        return tree if tree in taxa else None
    a,b=(induced(child,taxa) for child in tree)
    return b if a is None else a if b is None else (a,b)


def verify():
    taxa=tuple(range(4))
    qs=list(combinations(taxa,3))
    unions={0}
    for tree in trees(taxa):
        m=0
        for i,q in enumerate(qs):
            a,b=induced(tree,q)
            m|=1<<(3*i+q.index(a if isinstance(a,int) else b))
        unions|={u|m for u in unions}
    checked=0
    for data in product(range(1,8),repeat=4):
        p={q:{q[i] for i in range(3) if v&(1<<i)} for q,v in zip(qs,data)}
        if len({x for q,outs in p.items() if len(outs)>1 for x in q})==4:
            continue
        mask=sum(v<<(3*i) for i,v in enumerate(data))
        assert (reduce_instance(taxa,p) is not None)==(mask in unions)
        witness=construct_network(taxa,p)
        assert (witness is not None)==(mask in unions)
        if witness is not None:
            assert profile_from_graph(4,*witness[1:])==p
        checked+=1
    for m in range(1,8):
        p={(0,1,2):{i for i in range(3) if m>>i&1}}
        word=search(range(3),p)
        assert word is not None and profile_from_graph(3,*graph(3,word))==p
    rng=Random(14309)
    histories=0
    for n in range(3,8):
        for _ in range(95):
            state=initial(n); history=[]
            for step in range(rng.randrange(13)):
                w=state[0]
                if w<2 or w<8 and rng.randrange(2):
                    op="split",rng.randrange(w),-1
                else:
                    op=("join",*sorted(rng.sample(range(w),2)))
                state=advance(state,op);history.append(op)
            while state[0]>1:
                op=("join",*sorted(rng.sample(range(state[0]),2)))
                state=advance(state,op);history.append(op)
            root,arcs=graph(n,history)
            p=profile_from_graph(n,root,arcs)
            assert p==profile_from_graph(n,*simplify(n,root,arcs))
            expected=tuple(sum(1<<q.index(x) for x in p[q]) for q in combinations(range(n),3))
            assert masks(state)==expected and reduce_instance(range(n),p) is not None
            histories+=1
    print(f"{checked} four-taxon anchor cases against unions of binary trees, seven uncapped three-taxon witnesses and {histories} full switching/normalization comparisons passed")


if __name__=="__main__":
    verify()
