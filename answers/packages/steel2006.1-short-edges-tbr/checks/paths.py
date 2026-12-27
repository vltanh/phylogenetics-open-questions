"""Compare cut paths, root moments and graph scores by exact enumeration at p=1/10."""
from fractions import Fraction
from functools import cache
from itertools import product

from certificate import join, path, send
from enumerate import are_tbr, edge, scores_and_pattern_weights, splits, trees

DEN = 10
H = Fraction(DEN-2,DEN)
ONE = Fraction(1)


def combine(x,y):
    if not x:
        return y
    if not y:
        return x
    return x if x==y else 0


def conflict(a,b):
    return int(a*b<0)


def options(n,adj,u,parent):
    """List changes to the edge set, the two moments and a table of Fitch outcomes."""
    if u<n:
        sign = tuple(1-2*((m>>u)&1) for m in range(1<<n))
        yield set(),set(),(ONE,ONE),(ONE,ONE),sign,sign
        return

    @cache
    def children(x,y):
        return tuple(z for z in adj[y] if z!=x)

    @cache
    def message(x,y):
        if y<n:
            return (ONE,H)
        a,b = children(x,y)
        return send(join(message(y,a),message(y,b)),H)

    @cache
    def fitch(x,y,m):
        if y<n:
            return 1-2*((m>>y)&1)
        a,b = children(x,y)
        return combine(fitch(y,a,m),fitch(y,b,m))

    x,y = children(parent,u)
    old = join(message(u,x),message(u,y))
    orig = tuple(fitch(parent,u,m) for m in range(1<<n))
    yield set(),set(),old,old,orig,orig

    def visit(v,w,passed):
        for target in children(v,w):
            sister, = (t for t in children(v,w) if t!=target)
            word = passed+[(w,sister),(w,target)]
            first,last = path([message(*i) for i in word],H,1/H)
            assert first==old
            gone = {edge(u,x),edge(u,y),edge(w,target)}
            added = {edge(x,y),edge(u,w),edge(u,target)}
            new = []
            for mask in range(1<<n):
                a = 0
                for i,j in word:
                    a = combine(a,fitch(i,j,mask))
                new.append(a)
            yield gone,added,old,last,orig,new
            yield from visit(w,target,passed+[(w,sister)])

    yield from visit(u,x,[(u,y)])
    yield from visit(u,y,[(u,x)])


def cost(a,b):
    return a[0]*b[0]-H*a[1]*b[1]


def run(n):
    full = (1<<n)-1
    rows = {splits(n,g):(g,*scores_and_pattern_weights(n,g,DEN)) for g in trees(n)}
    for tg,(g,sg,wg) in rows.items():
        adj = [[] for _ in range(2*n-2)]
        for i,j in g:
            adj[i].append(j)
            adj[j].append(i)
        seen = set()
        for x,y in g:
            for a,b in product(options(n,adj,x,y),options(n,adj,y,x)):
                u = (g-a[0]-b[0]) | a[1] | b[1]
                th = splits(n,u)
                if th==tg:
                    assert not a[0] and not b[0]
                    continue
                seen.add(th)
                _,sh,_ = rows[th]
                diff = [j-i for i,j in zip(sg,sh)]
                assert diff==[conflict(r,s)-conflict(v,w)
                              for v,w,r,s in zip(a[4],b[4],a[5],b[5])]
                gap = Fraction(sum(d*w for d,w in zip(diff,wg)),sum(wg))
                assert 2*gap==cost(a[3],b[3])-cost(a[2],b[2])
                assert gap>0
        assert seen=={t for t in rows if t!=tg and are_tbr(tg,t,full)}
    print(f"All cuts, reconnections, patterns and expected differences passed at n={n}.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled")
    for n in range(4,7):
        run(n)
