#!/usr/bin/env python3
"""Independent exact checks. Standard library only.

The finite computations supplement the algebraic proofs. Tree generation starts
with the three-leaf star and inserts each new leaf in every existing edge.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import math

ROOT = Path(__file__).resolve().parents[1]
SEED = ((0, 2, 1, 4), (0, 1, 2, 5), (0, 3, 1, 5))
TARGET = (1 << 1) | (1 << 4) | (1 << 5)


def edge_counts(cut, quartet):
    a, b, c, d = quartet
    cross = lambda x, y: ((cut >> x) & 1) != ((cut >> y) & 1)
    return (sum(cross(x, y) for x, y in ((a,c),(a,d),(b,c),(b,d))),
            sum(cross(x, y) for x, y in ((a,b),(c,d))))


def displays_cut(cut, quartet):
    a, b, c, d = quartet
    bit = lambda x: (cut >> x) & 1
    return bit(a) == bit(b) and bit(c) == bit(d) and bit(a) != bit(c)


def trees(n):
    if n == 3:
        return [((0, -1), (1, -1), (2, -1))]
    out = []
    for old in trees(n - 1):
        for index, (u, v) in enumerate(old):
            node = 2 - n
            out.append(old[:index] + old[index+1:] +
                       ((u, node), (v, node), (n - 1, node)))
    return out


def graph_splits(n, edges):
    adjacency = defaultdict(list)
    for u, v in edges:
        adjacency[u].append(v)
        adjacency[v].append(u)
    splits = []
    for u, v in edges:
        seen, stack, mask = {v}, [u], 0
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            if x >= 0:
                mask |= 1 << x
            stack.extend(adjacency[x])
        if mask & 1:
            mask ^= (1 << n) - 1
        splits.append(mask)
    return frozenset(splits)


def seed_certificate():
    records, grouped = [], defaultdict(list)
    for mask in range(64):
        e = [edge_counts(mask, quartet) for quartet in SEED]
        gp, gq = e[0][0] + e[2][0], e[1][0]
        bp, bq = e[0][1] + e[2][1], e[1][1]
        # (4p+q)(bp*p+bq*q)-q(gp*p+gq*q)
        A, B, C = 4*bp, 4*bq + bp - gp, bq - gq
        alpha, beta, gamma = Fraction(A,4), Fraction(B) + Fraction(A,4), Fraction(C) + Fraction(A,2)
        assert alpha >= 0 and beta >= 0 and gamma >= 0
        zero = (A, B, C) == (0, 0, 0)
        assert zero == (mask in (0, 13, 50, 63))
        assert zero or alpha > 0
        G, bad = gp + gq, bp + bq
        if 0 < mask < 63:
            assert bad > 0
            assert G <= 5*bad
            assert (G == 5*bad) == (mask in (13, 50))
        record = dict(mask=mask, side=[i for i in range(6) if mask >> i & 1],
                      Gp=gp, Gq=gq, Bp=bp, Bq=bq,
                      deficit_coefficients=[A,B,C], G=G, B=bad,
                      agreement=sum(displays_cut(mask,q) for q in SEED))
        records.append(record)
        grouped[(gp,gq,bp,bq,A,B,C)].append(mask)
    assert len(grouped) == 17
    for p in range(1, 10):
        for q in range(1, 15):
            values = [(Fraction(p*r['Gp']+q*r['Gq'],p*r['Bp']+q*r['Bq']),r['mask'])
                      for r in records if 0 < r['mask'] < 63]
            best = max(v for v,_ in values)
            wins = [mask for v,mask in values if v == best]
            H = 4*p*p-p*q-2*q*q
            assert (50 in wins) == (H >= 0)
            if H > 0:
                assert wins == [13,50]
    return records


def literal_tree_check():
    all_trees = trees(6)
    assert len(all_trees) == 105
    split_systems = [graph_splits(6,edges) for edges in all_trees]
    assert len(set(split_systems)) == 105
    scores = [sum(any(displays_cut(cut,q) for cut in splits) for q in SEED)
              for splits in split_systems]
    assert max(scores) == 3
    assert scores.count(3) == 1
    constrained = [score for score,splits in zip(scores,split_systems) if TARGET in splits]
    assert constrained and set(constrained) == {2}
    witness = all_trees[scores.index(3)]
    return dict(tree_count=105, optimum=3, optimum_tree_count=1,
                trees_containing_target=len(constrained), target_scores=sorted(set(constrained)),
                source_edges=witness)


def expanded(t,a,b):
    sizes = (t,1,a,b,b,a)
    classes, start = [], 0
    for size in sizes:
        classes.append(tuple(range(start,start+size)))
        start += size
    quartets = [tuple(choice) for pattern in SEED
                for choice in product(*(classes[i] for i in pattern))]
    target = sum(1 << x for i in (1,4,5) for x in classes[i])
    assert len(quartets) == t*a*(a+2*b)
    assert len({frozenset(q) for q in quartets}) == len(quartets)
    assert set().union(*(set(q) for q in quartets)) == set(range(start))
    # Literal source's three central branch cuts.
    source = [sum(1 << x for i in pair for x in classes[i]) for pair in ((0,3),(1,4),(2,5))]
    assert all(any(displays_cut(cut,q) for cut in source) for q in quartets)
    assert sum(displays_cut(target,q) for q in quartets) == 2*t*a*b
    assert all(edge_counts(target,q) in ((4,0),(2,2)) for q in quartets)
    return start,classes,quartets,target


def expanded_check(t,a,b):
    assert 4*b*b-a*b-2*a*a > 0
    n,classes,quartets,target = expanded(t,a,b)
    expected = Fraction(4*b+a,a)
    winners, minimum_gap = [], None
    for cut in range(1, 1 << n):
        if cut == (1 << n)-1:
            continue
        contributions = [edge_counts(cut,q) for q in quartets]
        G = sum(g for g,bad in contributions)
        B = sum(bad for g,bad in contributions)
        assert B > 0
        ratio = Fraction(G,B)
        assert ratio <= expected
        if ratio == expected:
            winners.append(cut)
        else:
            gap = expected-ratio
            minimum_gap = gap if minimum_gap is None else min(minimum_gap,gap)
    assert set(winners) == {target, target ^ ((1 << n)-1)}
    # An independent representative count checks the averaging identity for all cuts
    # of the smallest examples, including projected trivial cuts.
    if n <= 8:
        p,q = a*b,a*a
        for cut in range(1 << n):
            EG = EB = 0
            for reps in product(*classes):
                projection = sum(((cut >> x)&1) << i for i,x in enumerate(reps))
                c = [edge_counts(projection,qq) for qq in SEED]
                EG += p*c[0][0]+q*c[1][0]+p*c[2][0]
                EB += p*c[0][1]+q*c[1][1]+p*c[2][1]
            raw = [edge_counts(cut,qq) for qq in quartets]
            assert EG == a*a*b*b*sum(g for g,bad in raw)
            assert EB == a*a*b*b*sum(bad for g,bad in raw)
    return dict(t=t,a=a,b=b,n=n,m=len(quartets),ratio=str(Fraction(2*b,a+2*b)),
                nontrivial_oriented_cuts=(1<<n)-2,unique_split=True,
                smallest_ratio_gap=str(minimum_gap))


def recurrence_check():
    a,b=1,1
    rows=[]
    for k in range(12):
        W=a+2*b
        assert 4*b*b-a*b-2*a*a == 1
        assert W >= k+3
        ratio=Fraction(2*b,W)
        assert ratio*ratio-7*ratio+4 == Fraction(-2,W*W)
        assert 0 < ratio < 1
        rows.append(dict(k=k,a=a,b=b,W=W,ratio=str(ratio),n=2+2*a+2*b,m=a*W))
        new_a,new_b=19*a+32*b,16*a+27*b
        assert new_a+2*new_b >= W+1
        a,b=new_a,new_b
    # Symbolic invariant, coefficient order a^2,ab,b^2.
    assert (4*16**2-19*16-2*19**2,
            8*16*27-(19*27+32*16)-4*19*32,
            4*27**2-32*27-2*32**2) == (-2,-1,4)
    return rows


def sharp_check():
    """Check the color transform on every bit pattern and certify a finite hierarchy."""
    from itertools import combinations
    ratios = []
    for k in (1, 2, 3, 10, 100, 10000):
        r = 2 + Fraction(1,k)
        s = Fraction(k+1,3*k+1)
        assert s*(r+1) == r-1 and Fraction(8,9*k) < r-2
        assert Fraction(4,9*k)*s < r-2 and s-Fraction(1,3) == Fraction(2,9*k+3)
        ratios.append(str(s))

    good = ((0,2),(0,3),(1,2),(1,3))
    bad = ((0,1),(2,3))
    def energies(x):
        return [sum((x[a]-x[b])**2 for a,b in edges) for edges in (good,bad)]

    for r in (Fraction(3), Fraction(201,100)):
        s = (r-1)/(r+1)
        for bits in product((0,1),repeat=8):
            u = [Fraction(a+b,2) for a,b in zip(bits[::2],bits[1::2])]
            v = [Fraction(a-b,2) for a,b in zip(bits[::2],bits[1::2])]
            gu,bu = energies(u)
            gv,bv = energies(v)
            G = B = 0
            for pair in combinations(range(4),2):
                y = [bits[2*i+int(i in pair)] for i in range(4)]
                p = s/2 if pair in bad else (1-s)/4
                g,b = energies(y)
                G += p*g
                B += p*b
            assert G-r*B == gu-r*bu-s*(gv-2*bv)-(r-2)*bv

    # Construct the position Laplacians directly from all quartet draws.
    # Ground the anchor to remove the constant direction.
    depth, block = 5, 2
    N = block * 2**depth
    def zero():
        return [[0]*N for _ in range(N)]
    G, B = zero(), zero()
    weights = [2**j * 2 * math.comb(m,2) * m
               for j in range(depth) for m in [N >> (j+1)]]
    scale = math.lcm(*weights)
    for j,den in enumerate(weights):
        m = N >> (j+1)
        for start in range(0,N,m):
            sibling = start ^ m
            for i,h in combinations(range(start,start+m),2):
                for l in range(sibling,sibling+m):
                    q = i,h,l,N
                    for mat,edges in ((G,good),(B,bad)):
                        for a,b in edges:
                            x,y = q[a],q[b]
                            mat[x][x] += scale//den
                            if y != N:
                                mat[y][y] += scale//den
                                mat[x][y] -= scale//den
                                mat[y][x] -= scale//den

    def positive(a,b):
        # Exact Schur complements of a*G+b*B. Positive pivots certify strictness.
        mat = [[Fraction(a*G[i][j]+b*B[i][j]) for j in range(N)] for i in range(N)]
        for h in range(N):
            assert mat[h][h] > 0
            for i in range(h+1,N):
                f = mat[i][h]/mat[h][h]
                for j in range(h+1,N):
                    mat[i][j] -= f*mat[h][j]
    r = Fraction(11,3)
    s = (r-1)/(r+1)
    positive(-1,r)
    positive(s,r-2-2*s)
    for t in range(1,7):
        for w in range(1,t+1):
            q = [x for x in product(range(t),repeat=4) if sum(x)%t < w]
            assert len(q) == t**3*w
            for i,j in combinations(range(4),2):
                pairs = Counter((x[i],x[j]) for x in q)
                assert len(pairs) == t*t and set(pairs.values()) == {t*w}
    return dict(depth=depth, block_size=block, positions=N+1, ratio=str(r),
                agreement=str(s), parameter_examples=ratios)


def main():
    report = dict(seed_cuts=seed_certificate(),trees=literal_tree_check(),
                  expanded=[expanded_check(*params) for params in
                            ((1,1,1),(2,1,1),(3,1,1),(1,1,2),(1,2,2),(2,2,2))],
                  pell=recurrence_check(),
                  pell_limiting_constant='(7-sqrt(33))/2',
                  sharp=sharp_check())
    expanded(1,7,6)
    expanded(1,51,43)
    destination=ROOT/'checks'/'results.json'
    destination.write_text(json.dumps(report,indent=2)+'\n')
    print('PASS: 64 symbolic seed cuts; 105 literal trees; 6 exhaustive expanded instances; 12 exact Pell steps.')
    print('All arithmetic certificates used integers or fractions; no floating-point proof step.')
    print('Results: '+str(destination.relative_to(ROOT)))

if __name__=='__main__':
    main()
