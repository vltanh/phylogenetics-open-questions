from collections import Counter
from functools import lru_cache
from itertools import product, permutations

def histogram(reference, counts, cap=None, subst=None, gap=0):
    """Exact histogram; cap is for LCS only. Otherwise linear-gap global scoring."""
    if any(c < 0 for c in counts.values()): raise ValueError('negative count')
    alphabet = tuple(sorted(counts)); m = len(reference)
    lcs = subst is None
    if not lcs and cap is not None: raise ValueError('cap only supported for LCS')
    if cap is not None and cap < 0: raise ValueError('negative cap')
    def clip(x): return x if cap is None else min(cap,x)
    def step(old, a):
        row = [0 if lcs else old[0] + gap]
        for j,b in enumerate(reference,1):
            w = int(a==b) if lcs else subst(b,a)
            g = 0 if lcs else gap
            row.append(clip(max(old[j]+g,row[-1]+g,old[j-1]+w)))
        return tuple(row)
    @lru_cache(None)
    def visit(c,row):
        if not any(c): return Counter({row[-1]:1})
        out=Counter()
        for i,a in enumerate(alphabet):
            if c[i]:
                d=c[:i]+(c[i]-1,)+c[i+1:]
                out.update(visit(d,step(row,a)))
        return out
    init=tuple(0 if lcs else j*gap for j in range(m+1))
    return visit(tuple(counts[a] for a in alphabet),init)

def distinct_words(c):
    if any(v < 0 for v in c.values()): raise ValueError('negative count')
    a=tuple(sorted(c))
    def rec(counts,prefix):
        if not any(counts):
            yield prefix; return
        for i,b in enumerate(a):
            if counts[i]: yield from rec(counts[:i]+(counts[i]-1,)+counts[i+1:],prefix+(b,))
    yield from rec(tuple(c[b] for b in a),())

def double_histogram(cx,cy,**kwargs):
    out=Counter()
    for x in distinct_words(cx): out.update(histogram(x,cy,**kwargs))
    return out

def independent_lcs(x,y):
    ss=lambda a:{tuple(a[i] for i in range(len(a)) if mask>>i&1) for mask in range(1<<len(a))}
    return max(map(len,ss(x)&ss(y)))

def verify():
    cases=0
    for m in range(5):
      for n in range(5):
        for x in product('AB',repeat=m):
          for a in range(n+1):
            c={'A':a,'B':n-a}
            ys=set(permutations('A'*a+'B'*(n-a)))
            exact=Counter(independent_lcs(x,y) for y in ys)
            assert histogram(x,c)==exact
            for k in range(min(m,n)+2):
                capped=Counter()
                for s,v in exact.items(): capped[min(s,k)]+=v
                assert histogram(x,c,cap=k)==capped
            cases+=1
    xs=set(permutations('AABB'))
    exact=Counter(independent_lcs(x,y) for x in xs for y in xs)
    assert double_histogram({'A':2,'B':2},{'A':2,'B':2})==exact
    assert exact==Counter({2:8,3:22,4:6})
    print(exact)
    print(f'{cases} conditional histograms and all thresholds verified; 36 double-null pairs')
if __name__=='__main__': verify()
