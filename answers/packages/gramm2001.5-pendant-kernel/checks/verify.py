from itertools import combinations
from random import Random
from modules import certify,discover,displayed,generate,minimum,outgroup,partner,reduce_once,restricted_value,quotient,weighted_minimum


def sample(m,table):
    X={0,1,2,3}
    M=set(range(4,4+m))
    V=X|M
    first,*others=sorted(M)
    R=first
    for x in others:
        R=R,x
    data={}
    for q in combinations(sorted(V),4):
        a=M.intersection(q)
        z=X.intersection(q)
        if len(a)==0:
            data[q]=(0,1)
        elif len(a)==1:
            x,=a
            data[q]=x,table[tuple(sorted(z))]
        elif len(a)==2:
            data[q]=tuple(a)
        elif len(a)==3:
            data[q]=next(iter(z)),outgroup(R,a)
        else:
            data[q]=displayed(R,q)
    return V,M,data


def main():
    rng=Random(728)
    X=list(range(4))
    triples=list(combinations(X,3))
    for m in (2,3):
        for _ in range(5):
            table={q:rng.choice(q) for q in triples}
            V,M,data=sample(m,table)
            assert frozenset(M) in discover(V,data)
            assert restricted_value(M,V,data)==minimum(V,data)
            for k in (0,1,2):
                W,smaller,reduction=reduce_once(V,data,k)
                assert min(minimum(V,data),k+1)==min(minimum(W,smaller),k+1)
    # Independently clone two leaves of a four-label input and graft a cherry
    # at each. Every table in this family has disjoint certifiable modules.
    P=[{0,1},{2,3},{4},{5},{6}]
    for trial in range(3):
        V=set(range(7))
        body={q:rng.choice(list(combinations(q,2))) for q in combinations(range(5),4)}
        data={}
        for q in combinations(sorted(V),4):
            repeated=next((part for g in P if len(part:=g.intersection(q))==2),None)
            if repeated is not None:
                data[q]=tuple(repeated)
            else:
                ls=[next(i for i,g in enumerate(P) if x in g) for x in q]
                pref=body[tuple(sorted(ls))]
                data[q]=tuple(x for x,i in zip(q,ls) if i in pref)
        rep,obs,weights=quotient(V,data,P[:2])
        assert minimum(V,data)==weighted_minimum(rep,obs,weights)
    # Pairs of the outside triples prescribed by the new taxon's agreement
    # with a fixed quartet. This profile cannot be realized without one error.
    from itertools import product
    for values in product(*triples):
        table=dict(zip(triples,values))
        V,M,data=sample(2,table)
        V1=V-{max(M)}
        data1={q:v for q,v in data.items() if set(q)<=V1}
        if restricted_value(M,V,data)==2 and minimum(V1,data1)==1:
            assert minimum(V,data)==2
            print('Sharp four-outside witness, partners:',values)
            break
    else:
        raise AssertionError('missing sharp example')
    print('10 exact compression comparisons and 30 before/after capped-optimum comparisons, and 3 disjoint-group quotients.')


if __name__=='__main__':
    main()
