#!/usr/bin/env python3
"""Canonical-column MPPH two-approximation, with a self-contained PPH backend.

The feasibility backend uses the classical binary phase-equation formulation,
solved by bit-packed Gaussian elimination. It is polynomial, not a claimed
implementation of the published linear-time PPH algorithms.
"""
import argparse
import json
import sys
from itertools import combinations

def flip(x):
    return x if x == 2 else 1-x

def normalize(G):
    G = [tuple(row) for row in G]
    if not G:
        return [], [], 0
    m = len(G[0])
    if any(len(row) != m or any(x not in (0,1,2) for x in row) for row in G):
        raise ValueError('Expected a rectangular matrix over 0,1,2')
    reps = []
    index = {}
    mapping = []
    for j in range(m):
        c = tuple(row[j] for row in G)
        if all(x == 0 for x in c) or all(x == 1 for x in c):
            mapping.append((None, c[0]))
            continue
        f = tuple(flip(x) for x in c)
        key = min(c, f)
        if key not in index:
            index[key] = len(reps)
            reps.append(key)
        mapping.append((index[key], int(c != key)))
    R = [tuple(c[i] for c in reps) for i in range(len(G))]
    return R, mapping, len(reps)

def expand(h, mapping):
    return tuple(b if j is None else h[j] ^ b for j,b in mapping)

def check_reduction(G, R, mapping, d):
    """Check the exact structural certificate used by the Lean theorem.

    Constants are reconstructed, every variable has a representative, and
    projection followed by expansion fixes every original genotype row.
    All-2 columns are deliberately retained.
    """
    if not G:
        assert not R and not mapping and d == 0
        return
    representatives = {}
    for j, (k, e) in enumerate(mapping):
        if k is not None:
            representatives.setdefault(k, (j, e))
    assert set(representatives) == set(range(d))
    for g, r in zip(G, R):
        projected = tuple(flip(g[j]) if e else g[j]
                          for k in range(d) for j,e in [representatives[k]])
        restored = tuple(e if k is None else
                         (flip(r[k]) if e else r[k]) for k,e in mapping)
        assert projected == r and restored == tuple(g)
    columns = [tuple(r[k] for r in R) for k in range(d)]
    for i, column in enumerate(columns):
        assert not all(x == 0 for x in column)
        assert not all(x == 1 for x in column)
        for prior in columns[:i]:
            assert column != prior
            assert column != tuple(flip(x) for x in prior)

def phase_solution(G):
    if not G:
        return []
    n, m = len(G), len(G[0])
    var = {(r,j):k for k,(r,j) in enumerate((r,j) for r in range(n) for j in range(m) if G[r][j]==2)}
    equations = []
    for r in range(n):
        cells = [var[r,j] for j in range(m) if G[r][j]==2]
        if cells:
            equations.append((1 << cells[0],0))
    for i,j in combinations(range(m),2):
        forced = 0
        doubles = []
        for r,row in enumerate(G):
            a,b = row[i],row[j]
            if a==2 and b==2:
                doubles.append(r)
            else:
                for x in ((0,1) if a==2 else (a,)):
                    for y in ((0,1) if b==2 else (b,)):
                        forced |= 1 << (2*x+y)
        if forced == 15:
            return None
        if not doubles:
            continue
        allowed = [b for b,mask in ((0,9),(1,6)) if forced|mask != 15]
        if not allowed:
            return None
        def pairmask(r):
            return (1 << var[r,i]) ^ (1 << var[r,j])
        base = pairmask(doubles[0])
        for r in doubles[1:]:
            equations.append((base ^ pairmask(r),0))
        if len(allowed)==1:
            equations.append((base,allowed[0]))
    basis = {}
    for mask, rhs in equations:
        while mask:
            pivot = mask.bit_length()-1
            if pivot not in basis:
                basis[pivot] = (mask,rhs)
                break
            q,b = basis[pivot]
            mask ^= q
            rhs ^= b
        if not mask and rhs:
            return None
    sol = 0
    for pivot,(mask,rhs) in sorted(basis.items()):
        value = rhs ^ ((mask & sol).bit_count() & 1)
        if value:
            sol |= 1 << pivot
    H = set()
    for r,row in enumerate(G):
        h = tuple(((sol >> var[r,j]) & 1) if x==2 else x for j,x in enumerate(row))
        q = tuple(1-h[j] if x==2 else x for j,x in enumerate(row))
        H.update((h,q))
    return sorted(H)

def compatible(H):
    if not H:
        return True
    return all(len({(h[i],h[j]) for h in H}) < 4 for i,j in combinations(range(len(H[0])),2))

def resolves(G,H):
    generated = {tuple(a if a==b else 2 for a,b in zip(x,y)) for x in H for y in H}
    return all(tuple(g) in generated for g in G)

def approximate(G):
    G = [tuple(row) for row in G]
    R,mapping,d = normalize(G)
    check_reduction(G,R,mapping,d)
    H = phase_solution(R)
    if H is None:
        return None
    expanded = sorted({expand(h,mapping) for h in H})
    assert compatible(expanded) and resolves(G,expanded)
    if G:
        assert len(expanded) <= d+1
    else:
        assert not expanded
    return {'haplotypes': expanded, 'reduced_columns':d,
            'lower_bound': (d+4)//2 if d else int(bool(G))}

def sharp_family(r):
    if r<2:
        raise ValueError('r>=2')
    G=[tuple([2*int(i==k) for k in range(1,r+1)]+[2*int(i<=j) for j in range(2,r+1)]) for i in range(1,r+1)]
    good=[(0,)*(2*r-1)]+[tuple(int(x==2) for x in row) for row in G]
    bad=[(0,)*(2*r-1), tuple([1]+[0]*(r-1)+[1]*(r-1))]
    bad += [tuple([int(k==i) for k in range(1,r+1)]+[0]*(r-1)) for i in range(2,r+1)]
    bad += [tuple([0]*r+[int(j>=i) for j in range(2,r+1)]) for i in range(2,r+1)]
    assert len(set(good))==r+1 and len(set(bad))==2*r
    assert compatible(good) and compatible(bad)
    assert resolves(G,good) and resolves(G,bad)
    assert normalize(G)[2]==2*r-1
    return G,good,bad

def decision_kernel(G, budget):
    """Return an equivalent decision instance or a certified no answer.

    The emitted genotype matrix is deduplicated.  Original-coordinate recovery
    data is deliberately not included in the decision kernel size.
    """
    if not isinstance(budget,int) or budget < 0:
        raise ValueError('budget must be a nonnegative integer')
    G = [tuple(row) for row in G]
    R,mapping,d = normalize(G)
    check_reduction(G,R,mapping,d)
    R = sorted(set(R))
    if not G:
        return {'status':'yes','genotypes':[],'budget':budget,'entries':0}
    if budget == 0:
        return {'status':'no','reason':'nonempty input needs at least one haplotype'}
    if budget == 1:
        return {'status':'yes' if d==0 else 'no',
                'reason':'one haplotype iff every column is homogeneous binary'}
    if d > 2*budget-3:
        return {'status':'no','reason':'too many distinct nonconstant column classes'}
    if len(R) > budget**2:
        return {'status':'no','reason':'too many distinct genotype rows'}
    return {'status':'kernel','genotypes':R,'budget':budget,'entries':len(R)*d}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', nargs='?', help='JSON matrix; omitted means stdin')
    parser.add_argument('--sharp', type=int, metavar='R',
                        help='emit the sharpness family, with both valid solutions')
    parser.add_argument('--kernel', type=int, metavar='H',
                        help='emit the decision kernel for haplotype budget H')
    args = parser.parse_args()
    if args.sharp is not None:
        G, good, bad = sharp_family(args.sharp)
        print(json.dumps({'genotypes':G,'optimal':good,'alternative':bad,
                          'ratio':len(bad)/len(good)},indent=2))
        return
    if args.input:
        with open(args.input, encoding='utf-8') as handle:
            data = json.load(handle)
    else:
        data = json.load(sys.stdin)
    G = data.get('genotypes') if isinstance(data,dict) else data
    if args.kernel is not None:
        print(json.dumps(decision_kernel(G,args.kernel),indent=2))
        return
    answer = approximate(G)
    print(json.dumps({'feasible':answer is not None, **(answer or {})},indent=2))

if __name__ == '__main__':
    main()
