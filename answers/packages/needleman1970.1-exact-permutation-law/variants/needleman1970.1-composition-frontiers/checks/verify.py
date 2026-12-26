"""Exact composition-conditioned counts. Python 3 standard library only."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import factorial, prod

def free_step(x, s, r, a):
    out = [0]
    for i, b in enumerate(x, 1):
        out.append(max(r[i], out[-1], r[i-1]+s(b,a)))
    return tuple(out)

def affine_step(x,s,ox,ex,oy,ey,state,a):
    p,h,best=state
    q=[]
    # First column: dummy zero predecessors do not beat the legal start.
    for i,b in enumerate(x):
        val=0 if i==0 else max(p[i-1],h[i-1]-oy,
            max((p[l]-ox-ex*(i-l-2) for l in range(i-1)),default=0))
        q.append(s(b,a)+val)
    return (tuple(q),tuple(max(0,h[i]-ey,p[i]) for i in range(len(x))),max(best,q[-1]))

def archive_step(x,s,gx,gy,archive,a):
    j=len(archive)
    q=[]
    for i,b in enumerate(x):
        candidates=[0] if i==0 or j==0 else []
        if i and j:
            candidates.extend(archive[k][i-1]-gy(j-k-1) for k in range(j))
            candidates.extend(archive[-1][l]-gx(i-l-1) for l in range(i))
        q.append(s(b,a)+max(candidates))
    return archive+(tuple(q),)

def affine_hist(x,counts,s,ox=0,ex=0,oy=0,ey=0):
    """Nonnegative exact cell scores and affine penalty parameters."""
    if any(v<0 for v in (ox,ex,oy,ey)) or any(s(b,a)<0 for b in x for a in counts):
        raise ValueError("Use archive_hist for negative scores or costs")
    z=(0,)*len(x)
    if not x or not sum(counts.values()):
        return {0:multinomial(counts)}
    return hist(counts,(z,z,0),lambda r,a:affine_step(x,s,ox,ex,oy,ey,r,a),
                lambda r:max(max(r[0]),r[2]))

def free_hist(x,counts,s):
    """Nonnegative exact cell scores, zero gap costs."""
    if any(s(b,a)<0 for b in x for a in counts):
        raise ValueError("Use archive_hist for negative scores")
    return hist(counts,(0,)*(len(x)+1),lambda r,a:free_step(x,s,r,a),lambda r:r[-1])

def archive_hist(x,counts,s,gx,gy):
    """Arbitrary exact rational scores and directional costs, gx(0)=gy(0)=0."""
    if gx(0)!=0 or gy(0)!=0:raise ValueError("Zero-length gaps must have zero cost")
    if not x or not sum(counts.values()):return {0:multinomial(counts)}
    return hist(counts,(),lambda r,a:archive_step(x,s,gx,gy,r,a),
                lambda r:max(max(r[-1]),max(col[-1] for col in r)))

def hist(counts,start,step,finish):
    letters=tuple(counts)
    rem=tuple(counts[a] for a in letters)
    if any(type(v) is not int or v<0 for v in rem):
        raise ValueError("Composition must contain nonnegative integers")
    states={(rem,start):1}
    for _ in range(sum(rem)):
        nxt=Counter()
        for (c,r),w in states.items():
            for i,a in enumerate(letters):
                if c[i]:
                    d=c[:i]+(c[i]-1,)+c[i+1:]
                    nxt[d,step(r,a)]+=w
        states=nxt
    out=Counter()
    for (_,r),w in states.items():out[finish(r)]+=w
    assert sum(out.values())==multinomial(counts)
    return dict(out)

def multinomial(c):
    return factorial(sum(c.values()))//prod(factorial(v) for v in c.values())

def distinct_words(counts):
    if not sum(counts.values()):
        yield ()
        return
    for a,n in counts.items():
        if n:
            c=counts.copy();c[a]-=1
            for suffix in distinct_words(c):yield (a,)+suffix

def both_hist(cx,cy,s,ox=0,ex=0,oy=0,ey=0):
    out=Counter()
    for x in distinct_words(cx):out.update(affine_hist(x,cy,s,ox,ex,oy,ey))
    assert sum(out.values())==multinomial(cx)*multinomial(cy)
    return dict(out)

def both_archive_hist(cx,cy,s,gx,gy):
    out=Counter()
    for x in distinct_words(cx):out.update(archive_hist(x,cy,s,gx,gy))
    assert sum(out.values())==multinomial(cx)*multinomial(cy)
    return dict(out)

def point(h,t):return Fraction(h.get(t,0),sum(h.values()))
def tail(h,t):return Fraction(sum(v for z,v in h.items() if z>=t),sum(h.values()))
def probability_ordered(h,t):
    return Fraction(sum(v for v in h.values() if v<=h.get(t,0)),sum(h.values()))

def necessary_path_score(x,y,s,gx,gy):
    """Independent recursive optimal score over original necessary paths."""
    if not x or not y:return 0
    m,n=len(x),len(y)
    @lru_cache(None)
    def rec(i,j):
        v=s(x[i],y[j]); ends=[0] if i==m-1 or j==n-1 else []
        for k in range(i+1,m):
            for l in range(j+1,n):
                if k==i+1 or l==j+1:ends.append(rec(k,l)-gx(k-i-1)-gy(l-j-1))
        return v+max(ends)
    return max(rec(i,j) for i in range(m) for j in range(n) if i==0 or j==0)

def verify():
    s=lambda a,b:2 if a==b else 1
    ntest=0; htest=0
    for m in range(1,5):
        for n in range(1,6):
            for x in product('AB',repeat=m):
                for z in range(n+1):
                    c={'A':z,'B':n-z}
                    for ox,ex,oy,ey in [(0,0,0,0),(1,2,3,1),(3,0,2,0)]:
                        gx=lambda k:0 if k==0 else ox+ex*(k-1)
                        gy=lambda k:0 if k==0 else oy+ey*(k-1)
                        brute=Counter()
                        for y in distinct_words(c):
                            exact=necessary_path_score(x,y,s,gx,gy)
                            state=((0,)*m,(0,)*m,0)
                            for a in y:state=affine_step(x,s,ox,ex,oy,ey,state,a)
                            assert max(max(state[0]),state[2])==exact
                            if not (ox or ex or oy or ey):
                                r=(0,)*(m+1)
                                for a in y:r=free_step(x,s,r,a)
                                assert r[-1]==exact
                            brute[exact]+=1;ntest+=1
                        assert affine_hist(x,c,s,ox,ex,oy,ey)==dict(brute);htest+=1
                        assert archive_hist(x,c,s,gx,gy)==dict(brute)
                        if not (ox or ex or oy or ey):
                            assert free_hist(x,c,s)==dict(brute)
    assert both_hist({'A':2,'B':2},{'A':1,'B':2},s)==dict(Counter(necessary_path_score(x,y,s,lambda k:0,lambda k:0) for x in distinct_words({'A':2,'B':2}) for y in distinct_words({'A':1,'B':2})))
    neg=lambda a,b:Fraction(3,2) if a==b else Fraction(-4,3)
    gx=lambda k:k*k
    gy=lambda k:Fraction(k*k,2)
    c={'A':2,'B':2}
    assert archive_hist(tuple('ABA'),c,neg,gx,gy)==dict(Counter(necessary_path_score(tuple('ABA'),y,neg,gx,gy) for y in distinct_words(c)))
    assert both_archive_hist(c,c,neg,gx,gy)==dict(Counter(necessary_path_score(x,y,neg,gx,gy) for x in distinct_words(c) for y in distinct_words(c)))
    print(f'{ntest} score comparisons, {htest} affine and archive histogram comparisons, free-gap and both-shuffled tests passed.')

if __name__=='__main__':verify()
