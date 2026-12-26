"""Finite population, serial and multilocus comparisons with exact arithmetic."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from math import comb
from pathlib import Path


def normalize(w):
    z = sum(w.values())
    assert z > 0 and min(w.values()) >= 0
    return {x: v/z for x, v in w.items() if v}


def collapse(w, stat):
    out = defaultdict(F)
    for x, v in w.items():
        out[stat(x)] += v
    return dict(out)


def power(p, q, alpha, stat):
    a, b = collapse(p, stat), collapse(q, stat)
    assert a.keys() == b.keys()
    left = alpha
    score = F(0)
    steps = []
    for r in sorted({b[x]/a[x] for x in a}, reverse=True):
        mass = sum(a[x] for x in a if b[x] == r*a[x])
        use = min(left, mass)
        steps.append((r, mass, use/mass))
        score += use*r
        left -= use
        if not left:
            break
    assert left == 0
    return score, steps


def joint(mode, t, n=4):
    rows = range(1, n)
    def root(i):
        return F(t**i, i*(n-i))
    def offspring(i, j):
        p = F(t*i, t*i+n-i)
        return comb(n, j)*p**j*(1-p)**(n-j)
    def w(i, j):
        if mode == "spatial":
            return sum(root(x)*offspring(x,i)*offspring(x,j) for x in rows)
        if mode == "serial":
            return root(i)*offspring(i,j)
        assert mode == "loci"
        return (root(i)+root(n-i))*(root(j)+root(n-j))
    return normalize({(i, j): w(i, j) + w(n-i, n-j)
                      for i, j in product(rows, repeat=2)})


def profile(x):
    return tuple(min(i,4-i) for i in x)


def kind(x):
    i, j = x
    if i == j != 2:
        return 0
    if j == 2 and i != 2:
        return 1
    if i == 2 and j != 2:
        return 2
    if i == j == 2:
        return 3
    return 4


def run(mode, t):
    p, q = joint(mode, 1), joint(mode, t)
    full = power(p, q, F(1,20), lambda x: x)
    compressed = power(p, q, F(1,20), kind)
    scores = power(p, q, F(1,20), profile)
    single = [power(p, q, F(1,20), lambda x: profile(x)[i])[0] for i in (0,1)]
    assert full == compressed
    assert all(v <= scores[0] <= full[0] for v in single)
    a, b = collapse(p, kind), collapse(q, kind)
    f = [a[i] for i in range(5)]
    g = [b[i] for i in range(5)]
    u, v = f[0]/(f[0]+f[4]), g[0]/(g[0]+g[4])
    return dict(null=f, alt=g, shared=[u, v], single=single, entropy=scores, full=full)


def compare(mode, t):
    r = run(mode, t)
    assert r['full'][0] >= r['entropy'][0] > max(r['single'])
    if mode != 'loci':
        assert r['full'][0] > r['entropy'][0]
        assert r['shared'][0] < r['shared'][1]
    else:
        assert r['full'][0] == r['entropy'][0]
    return r


def stable_test():
    # Condition on skew profiles and permit any distribution of the parent.
    match = []
    for x in (1, 2, 3):
        z = normalize({i: F(x**i * (4-x)**(4-i)) for i in (1, 3)})
        match.append(sum(a*a for a in z.values()))
    assert match == [F(41,50), F(1,2), F(41,50)]
    r = run("spatial", 4)["shared"][1]
    size = F(1,20)
    assert r > max(match)
    return {"neutral":match, "alternative":r, "power":size*r/max(match)}


def checks_illustration():
    return {str(t): {mode: compare(mode,t) for mode in ("spatial","serial","loci")}
            for t in (F(21,20), F(3,2), 4)}


def certificate(mode):
    # Interpolate the integer class masses at t = 1+x in the binomial basis.
    k = {"serial":4, "spatial":8, "loci":0}[mode]
    deg = {"serial":15, "spatial":27, "loci":6}[mode]
    def masses(t):
        d = [None, t+3, 2*t+2, 3*t+1]
        def row(i,j):
            return comb(4,j)*(t*i)**j*(4-i)**(4-j)
        def weight(i):
            return (4 if i != 2 else 3)*t**i
        def raw(i,j):
            if mode == "loci":
                return (weight(i)+weight(4-i))*(weight(j)+weight(4-j))
            def reduced(a):
                return weight(a)*(d[1]*d[2]*d[3]//d[a])**k
            if mode == "serial":
                return reduced(i)*row(i,j)
            return sum(reduced(a)*row(a,i)*row(a,j) for a in range(1,4))
        mass = collapse({x:raw(*x) for x in product(range(1,4),repeat=2)}, kind)
        assert normalize({i:F(v) for i,v in mass.items()}) == collapse(joint(mode,t),kind)
        return mass
    table = [masses(t) for t in range(1,deg+2)]
    pairs = [("0",i) for i in "1234"] + [("04",i) for i in "123"]
    pairs += [("041","23"),("042","13")]
    for a,b in pairs:
        def value(r,s):
            return sum(r[int(i)] for i in s)
        vals = [value(r,a)*value(table[0],b)-value(r,b)*value(table[0],a)
                for r in table]
        if mode == "loci" and (a,b) == ("0","4"):
            assert not any(vals)
            continue
        # Evaluate the same bracket in the monomial basis with exact fractions.
        coeff = [F(0)]*(deg+1)
        term = [F(1)]
        for j in range(deg+1):
            for i,v in enumerate(term):
                coeff[i] += vals[0]*v
            vals = [y-x for x,y in zip(vals,vals[1:])]
            term = [(x-j*y)/(j+1) for x,y in zip([0]+term,term+[0])]
        order = 4 if mode == "serial" and (a,b) == ("0","4") else 2
        assert not any(coeff[:order]) and coeff[order]>0 and min(coeff)>=0


def checks():
    for mode in ("serial","spatial","loci"):
        certificate(mode)
    return {"power":checks_illustration(), "conditional":stable_test()}


if __name__ == "__main__":
    data = json.loads(json.dumps(checks(), default=str))
    assert data == json.loads(Path(__file__).with_name("results.json").read_text())
    print("Neutral masses and exact powers agree with the recorded values.")
