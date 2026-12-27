"""Exact checks of quartet reconstruction using rooted coalescent enumeration."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from msc import area, candidates, certified_order, end_label, key, quartets, recover, recover_short, short_probe

TOP = ("a", "b", "c")
BOTTOM = ("b1", "b2", "b3")
P = (F(1,2),F(1,3),F(1,4))
W = (F(1,4),F(1,2),F(1,3),F(1,2),F(1,3),F(1,2))


def rooted(top, bottom, p, w, root):
    """Mixture of rooted trees with root inserted in the given spine edge.

    Process all branches up to the first merger. A disjoint merger on
    another branch gives the same unrooted split for a quartet.
    """
    out = defaultdict(F)
    last = len(w)
    before = (1+w[root])/2
    after = w[root]/before
    arms = [(list(range(root+1)), list(w[:root])+[before]),
            (list(range(last,root,-1)), list(w[root+1:][::-1])+[after])]
    for bits in product((False,True), repeat=3):
        mass = prod(v if b else 1-v for b,v in zip(bits,p))
        ports = {x:i+2 for i,x in enumerate(top)}
        ports[bottom[0]] = 1 if bits[0] else last
        ports[bottom[1]] = 0 if bits[1] else last
        ports[bottom[2]] = 0 if bits[2] else last-1
        for labels in combinations(top+bottom,4):
            unmerged = mass
            for arm, survival in arms:
                entering = []
                for pos,u in zip(arm,survival,strict=True):
                    entering.extend(x for x in labels if ports[x] == pos)
                    n = comb(len(entering),2)
                    if n:
                        for i,j in combinations(entering,2):
                            out[key(i,j,*sorted(set(labels)-{i,j}))] += unmerged*(1-u**n)/n
                        unmerged *= u**n
            a,b,c,d = labels
            for split in [key(a,b,c,d),key(a,c,b,d),key(a,d,b,c)]:
                out[split] += unmerged/3
    for a,b,c,d in combinations(top+bottom,4):
        v = [out[key(a,b,c,d)],out[key(a,c,b,d)],out[key(a,d,b,c)]]
        assert min(v)>0 and sum(v)==1
    return dict(out)


def witness():
    formal = quartets(TOP,BOTTOM,(2,3,4),(4,2,3,2,3,2),polynomial=True)
    physical = quartets(TOP,BOTTOM,P,W)
    for q in (formal, physical):
        assert list(candidates(q,TOP+BOTTOM)) == [BOTTOM]
        for t in combinations(TOP+BOTTOM,3):
            b = tuple(x for x in TOP+BOTTOM if x not in t)
            d = area(q,t,b)
            assert all(abs(area(q,r,s))==abs(d) for r in permutations(t) for s in permutations(b))
    assert recover(physical,TOP+BOTTOM)==(TOP,BOTTOM,P,W)
    print("PASS signed polynomial witness, positive witness and determinant permutations")


def check_parameters():
    prng = Random(1017)
    for n in range(3,7):
        top = tuple(f"t{i}" for i in range(n))
        for j in range(12):
            p = (P,(F(1,2),)*3,(F(1,4),)*3,(F(1,4),F(1,4),F(3,4)),
                 (F(2,3),F(1,3),F(1,2)),(F(1,1001),F(2,11),F(1000,1001)))[j//2]
            t = top[::-1] if j%2 else top
            labels = list(BOTTOM)
            prng.shuffle(labels)
            b = tuple(labels)
            w = tuple(F(prng.randrange(1,1024),1024) for _ in range(n+3))
            if j in (0,1,2,3):
                w = (F(9999,10000),)*(n+3)
            q = quartets(t,b,p,w)
            for attrs in permutations(b):
                assert end_label(q, (t[0],t[1],t[-1]),attrs)==b[0]
                assert end_label(q, (t[-1],t[1],t[0]),attrs)==b[2]
            wanted = (t,b,p,w) if t[0]<t[-1] else (
                t[::-1],b[::-1],tuple(1-x for x in p[::-1]),w[::-1])
            assert recover(q,top+b,b[::-1])==wanted
            if j>=10:
                assert recover(q,b+top)==wanted
            if n==3 and j in (0,2,5,8,11):
                for r in range(len(w)):
                    assert rooted(t,b,p,w,r)==q
    print("PASS internal survivals, equal and unequal inheritance, both orders and rooted coalescent laws")


def exceptional():
    special = (F(1,2),*W[1:])
    q = quartets(TOP,BOTTOM,P,special)
    assert set(candidates(q,TOP+BOTTOM)) == {TOP,BOTTOM}
    try:
        recover(q,TOP+BOTTOM)
    except ValueError:
        pass
    else:
        raise AssertionError("The determinant does not pick a unique bottom triple here")
    assert recover(q,TOP+BOTTOM,BOTTOM) == (TOP,BOTTOM,P,special)
    print("PASS ambiguous determinant certificate and exact recovery with known bottom set")


def five_labels():
    top = TOP[:2]
    for z in product((F(1,4),F(1,2),F(2,3)),repeat=3):
        for w in ((F(1,2),)*5,(F(2,3),F(3,4),F(1,3),F(2,5),F(7,8))):
            q = quartets(top,BOTTOM,z,w)
            assert rooted(top,BOTTOM,z,w,2)==q
            for b in permutations(BOTTOM):
                d,t = short_probe(q,top,b)
                assert set(t)=={(BOTTOM[i],BOTTOM[j]) for i,j in combinations(range(3),2)
                                if z[i]==z[j]}
                order = certified_order(q,top,b)
                assert set(t) <= order <= set(combinations(BOTTOM,2))
                assert {(j,i) for i,j in order} == certified_order(q,top[::-1],b)
                if z==(F(1,2),)*3 and w==(F(1,2),)*5:
                    x,y,h = (d[key] for key in BOTTOM)
                    assert x-y==y-h==F(1,64)
                if len(set(z))==1:
                    assert recover_short(q,top,b)==(top,BOTTOM,z,w)
                    assert recover_short(q,top[::-1],b)==(
                        top[::-1],BOTTOM[::-1],(1-z[0],)*3,w[::-1])
    z = tuple(F(i,100) for i in (51,50,49))
    w = (F(1,2),)*5
    q = quartets(top,BOTTOM,z,w)
    for r in range(len(w)):
        assert q == rooted(top,BOTTOM,z,w,r)
    d,t = short_probe(q,top,BOTTOM)
    assert not t
    u,m,v = BOTTOM
    assert d[u]-d[m] == d[m]-d[v] == F(2801,160000)
    bound = F(667,320000)
    assert certified_order(q,top,BOTTOM,bound) == set(combinations(BOTTOM,2))
    assert certified_order(q,top,BOTTOM,bound+F(1,1000000)) == {(u,v)}
    eps = F(1,1000)
    for i,j in combinations(BOTTOM,2):
        k, = set(BOTTOM)-{i,j}
        a,b = top
        entries = (key(a,i,j,k),key(b,i,j,k),key(a,j,i,k),
                   key(b,j,i,k),key(a,i,b,j),key(a,j,b,i))
        for signs in product((-1,1),repeat=len(entries)):
            noisy = dict(q)
            for split,s in zip(entries,signs):
                noisy[split] += s*eps
            assert (i,j) in certified_order(noisy,top,BOTTOM,eps)
    print("PASS five-label ties, homogeneous inverse and strict order under bounded errors")


if __name__ == "__main__":
    witness()
    check_parameters()
    exceptional()
    five_labels()
