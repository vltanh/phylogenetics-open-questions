"""Check the fibre compiler against scalar NJ, and the metric counterexample exactly."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import prod
from random import Random

from atlas import canonical, candidates, compile_trace, coordinates, fibre, realization_rank, spectrum_rank, split


def numeric_nj(n, distances):
    # Independent NJ on a scalar distance table; records edge splits at attachment.
    d = dict(zip(coordinates(n), distances))
    cl = {i:{i} for i in range(n)}
    leaves = frozenset(cl)
    trace, lengths = [], {}
    def at(i,j):
        return 0 if i==j else d[min(i,j),max(i,j)]
    for parent in range(n,2*n-3):
        live = sorted(cl)
        m = len(live)
        row = {i:sum(at(i,j) for j in live) for i in live}
        a,b = min(combinations(live,2), key=lambda p: ((m-2)*at(*p)-row[p[0]]-row[p[1]],p))
        trace.append((a,b))
        la = (at(a,b)+(row[a]-row[b])/(m-2))/2
        lengths[split(cl[a],leaves)] = la
        lengths[split(cl[b],leaves)] = at(a,b)-la
        cl[parent] = cl.pop(a) | cl.pop(b)
        for k in cl.keys()-{parent}:
            d[k,parent]=(at(a,k)+at(b,k)-at(a,b))/2
    for i in cl:
        j,k=cl.keys()-{i}
        lengths[split(cl[i],leaves)]=(at(i,j)+at(i,k)-at(j,k))/2
    return tuple(trace),lengths


def direct_linear_rank(rows):
    a=[list(row) for row in rows]
    i=0
    for j in range(len(a[0])):
        pivot=next((k for k in range(i,len(a)) if a[k][j]),None)
        if pivot is None:
            continue
        a[i],a[pivot]=a[pivot],a[i]
        for k in range(i+1,len(a)):
            ratio=a[k][j]/a[i][j]
            a[k]=[x-ratio*y for x,y in zip(a[k],a[i])]
        i+=1
        if i==len(a): break
    return i


def quartet(r):
    p=F(17,4)
    return (4,p*r,p/r,p/r,p*r,4)


def main():
    # Line, coincidence, negative Schur pivot and indefinite zero-diagonal residual.
    assert realization_rank(3,[2,8,4]) == 1
    assert realization_rank(5,[1]*10) == 0
    assert realization_rank(3,[1,2,3]) is None
    assert spectrum_rank([[0,1],[1,0]]) is None
    assert realization_rank(4,[4]*6) == 3
    target={(0,1)}
    weights={(0,):2,(1,):2,(2,):2,(3,):2,(0,1):F(17,16)}
    allowed=[p for p in permutations(range(4)) if split(frozenset(p[:2]),frozenset(range(4)))==(0,1)]
    assert len(allowed)==8
    for k in range(65):
        r=1+F(k,1024)
        x=quartet(r)
        assert realization_rank(4,x)==3
        assert list(fibre(4,3,x,target,weights,lex=True))==[((0,1),)]
        assert not list(fibre(4,2,x,target))
        if k:
            assert canonical(4,x,allowed)!=canonical(4,quartet(F(1)),allowed)
    wall=set(fibre(4,3,quartet(F(17,16))))
    assert wall=={((0,1),),((2,3),),((0,3),),((1,2),)}
    assert not list(fibre(4,3,quartet(F(9,8)),target))
    print("65 noncongruent rank-three quartets with identical five NJ lengths; wall and crossing verified.")
    rng=Random(246)
    tests=0
    for n in range(3,9):
        for _ in range(15):
            ds=[F(rng.randrange(2,30)) for _ in coordinates(n)]
            trace,expected=numeric_nj(n,ds)
            guards,forms=compile_trace(n,trace,lex=True)
            values=[F(2)**int(v) for v in ds]
            assert all(g.sign(values)>=int(strict) for strict,g in guards)
            for strict,g in guards:
                plus,minus=g.exponents()
                assert (prod(x**a for x,a in zip(values,plus))>prod(x**b for x,b in zip(values,minus))) == (g.sign(values)>0)
            assert forms.keys()==expected.keys()
            assert all(sum(c*x for c,x in zip(v,ds))==expected[e] for e,v in forms.items())
            assert direct_linear_rank(forms.values())==2*n-3
            tests+=1
    traces=0
    for n in range(3,7):
        E=coordinates(n)
        for trace in candidates(n):
            _,lengths=compile_trace(n,trace)
            # For additive path input each output row picks out its own input edge.
            for e,row in lengths.items():
                for edge in lengths:
                    w=sum(row[k] for k,(i,j) in enumerate(E) if (i in edge)!=(j in edge))
                    assert w==int(e==edge)
            traces+=1
    print(f"{tests} scalar NJ comparisons through eight taxa; exact path-matrix right inverses on all {traces} traces through six taxa.")


if __name__=="__main__": main()
