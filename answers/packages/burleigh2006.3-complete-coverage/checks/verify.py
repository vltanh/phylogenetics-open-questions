#!/usr/bin/env python3
"""Independent exact checks of literal unordered binary trees; no Lean invocation."""
from __future__ import annotations
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import argparse, json, time

# Empty tree is (), leaves are integers; internal nodes are pairs.
def join(a, b):
    if a == (): return b
    if b == (): return a
    return tuple(sorted((a, b), key=repr))

def comb_tree(xs):
    t = ()
    for x in reversed(xs): t = join(x, t)
    return t

def leaves(t):
    if t == (): return frozenset()
    if isinstance(t, int): return frozenset((t,))
    a, b = t
    la, lb = leaves(a), leaves(b)
    assert la and lb and la.isdisjoint(lb), (t, la, lb)
    return la | lb

def restrict(t, keep):
    if t == (): return ()
    if isinstance(t, int): return t if (keep >> t) & 1 else ()
    return join(restrict(t[0], keep), restrict(t[1], keep))

def clades(t):
    if t == (): return set()
    if isinstance(t, int): return {frozenset((t,))}
    return {leaves(t)} | clades(t[0]) | clades(t[1])

def bicomb(c, d, b):
    return join(comb_tree([x for x in c+d if (b >> x) & 1]),
                comb_tree([x for x in d+c if not ((b >> x) & 1)]))

def parity_laws(n, c):
    d = [x for x in range(n) if x not in c]
    laws = [Counter(), Counter()]
    for b in range(1 << n):
        laws[b.bit_count() % 2][bicomb(c, d, b)] += F(1, 1 << (n-1))
    return laws

def observed(law, keep):
    out = Counter()
    for t, w in law.items(): out[restrict(t, keep)] += w
    return +out

def clade_prob(law, c):
    return sum((w for t, w in law.items() if frozenset(c) in clades(t)), F(0))

def mix(a, b, t):
    out = Counter()
    for x, p in a.items(): out[x] += t*p
    for x, p in b.items(): out[x] += (1-t)*p
    return +out

def majority(m, p):
    return sum((F(comb(m,k))*p**k*(1-p)**(m-k)
                for k in range(m+1) if 2*k > m), F(0))

def check_family(n, c):
    d = [x for x in range(n) if x not in c]
    C, X = frozenset(c), frozenset(range(n))
    for b in range(1 << n):
        t = bicomb(c, d, b)
        assert leaves(t) == X
        S = frozenset(x for x in range(n) if (b >> x) & 1)
        assert (C in clades(t)) == (S == C or S.isdisjoint(C))
        # Direct flip identity, including empty and singleton retained sides.
        for x in range(n):
            keep = ((1 << n)-1) ^ (1 << x)
            assert restrict(t, keep) == restrict(bicomb(c,d,b ^ (1 << x)), keep)
    laws = parity_laws(n, c)
    hi, lo = laws[len(c) % 2], laws[1-len(c) % 2]
    assert sum(hi.values()) == sum(lo.values()) == 1
    ph, pl = clade_prob(hi,c), clade_prob(lo,c)
    assert pl == F(1, 1 << len(c))
    assert ph-pl == F(1, 1 << (n-1))
    # Complete distribution of the restricted tree, not only its clade marginals.
    for keep in range((1 << n)-1):
        assert observed(hi, keep) == observed(lo, keep)
    assert observed(hi, (1 << n)-1) != observed(lo, (1 << n)-1)
    a = 1-(ph+pl)/2
    yes, no = bicomb(c,d,0), bicomb(c,d,(1 << n)-1)
    R = mix(Counter({yes:F(1)}), Counter({no:F(1)}), a)
    qh, ql = mix(hi,R,F(1,2)), mix(lo,R,F(1,2))
    eps = F(1,1 << (n+1))
    assert clade_prob(qh,c) == F(1,2)+eps
    assert clade_prob(ql,c) == F(1,2)-eps
    for keep in (0, (1 << n)-2, (1 << n)-1-(1 << (n-1))):
        assert observed(qh,keep) == observed(ql,keep)
    return (1 << n)-1

def check_bootstrap():
    count = 0
    for m in range(1,41):
        for eps in (F(1,4),F(1,8),F(1,16),F(1,32)):
            ph,pl=F(1,2)+eps,F(1,2)-eps
            bh,bl=majority(m,ph),majority(m,pl)
            bound=1/(4*m*eps**2)
            assert bl <= bound and 1-bh <= bound
            assert bh-bl >= 1-1/(2*m*eps**2)
            for p in (ph,pl):
                weights=[F(comb(m,k))*p**k*(1-p)**(m-k) for k in range(m+1)]
                assert sum(weights) == 1
                assert sum(F(k)*w for k,w in enumerate(weights)) == m*p
                assert sum((F(k)-m*p)**2*w for k,w in enumerate(weights)) == m*p*(1-p)
            count += 1
    return count

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--max-exhaustive',type=int,default=6)
    ap.add_argument('--extended',action='store_true')
    ap.add_argument('--output',type=Path)
    args=ap.parse_args()
    started=time.monotonic()
    families=restrictions=0
    ranges=[]
    for n in range(3,args.max_exhaustive+1):
        number=0
        for k in range(2,n):
            for c in combinations(range(n),k):
                restrictions += check_family(n,list(c)); families += 1; number += 1
        ranges.append({'n':n,'families':number,'coverage':'every nontrivial clade, every proper mask'})
    if args.extended:
        for n in (7,8,9):
            sizes=sorted({2,n//2,n-1})
            for k in sizes:
                restrictions += check_family(n,list(range(k))); families += 1
            ranges.append({'n':n,'clade_sizes':sizes,'coverage':'specified clades, every proper mask'})
    bootstrap=check_bootstrap()
    result={'status':'passed','families':families,'proper_restriction_distribution_comparisons':restrictions,
            'ranges':ranges,'exact_bootstrap_parameter_cases':bootstrap,
            'seconds':round(time.monotonic()-started,3),'arithmetic':'fractions.Fraction',
            'tree_model':'literal unordered binary trees with smart suppression',
            'lean_compiled':False}
    text=json.dumps(result,indent=2)
    print(text)
    if args.output: args.output.write_text(text+'\n')
if __name__=='__main__': main()
