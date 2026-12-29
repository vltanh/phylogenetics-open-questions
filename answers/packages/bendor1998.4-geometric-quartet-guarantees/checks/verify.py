"""Exact checks for the dyadic construction. Python 3, standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm


def cells(k):
    for i, j in product(range(k), repeat=2):
        yield (i, i+1, j, j+1), (1, 0, 0)
    for j in range(k):
        yield (0, k, j, j+1), (0, Fraction(2,3), Fraction(4,3))
    for i in range(k):
        yield (i, i+1, 0, k), (Fraction(1,3), Fraction(2,3), 0)


def shell(h, depth):
    return range(1 << (h-depth-1), 1 << (h-depth))


MATCH = (((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2)))


def pattern(h, levels):
    i, ip, j, jp = levels
    for p, q, r, s in product(shell(h,i), shell(h,ip), shell(h,jp), shell(h,j)):
        da = (p << h) | r
        db = (q << h) | s
        yield (0, db, da, da ^ db)


def order_key(t, h, y_first):
    low = (1 << h)-1
    return ((t & low), t >> h) if y_first else (t >> h, t & low)


def pairings(vertices):
    return [tuple(sorted(tuple(sorted((vertices[a],vertices[b]))) for a,b in match))
            for match in MATCH]


def displayed(q, h, y_first):
    leaves = sorted(q[0]+q[1], key=lambda v: order_key(v, h, y_first))
    return tuple(sorted(leaves[:2])) in q


def verify(k, materialize):
    h = k+1
    ntaxa = 1 << (2*h)
    delta = Counter()
    profile = Counter()
    sx = sy = total = Fraction(0)
    direction_count = 0
    for levels, weights in cells(k):
        patterns = list(pattern(h, levels))
        direction_count += len(patterns)
        denom = len(patterns)
        xs = Counter()
        ys = Counter()
        local = Counter()
        for vs in patterns:
            topologies = pairings(vs)
            for qidx, q in enumerate(topologies):
                weight = weights[qidx]
                if not weight:
                    continue
                # Multipliers 2 and -1 are twice the paper's coefficients.
                for a,b in combinations(vs,2):
                    local[a ^ b] += weight*(2 if tuple(sorted((a,b))) in q else -1)
                xs[qidx] += displayed(q,h,False)
                ys[qidx] += displayed(q,h,True)
                if materialize:
                    atom = Fraction(weight, denom*ntaxa)
                    for t in range(ntaxa):
                        translated = tuple(sorted(tuple(sorted((a^t,b^t))) for a,b in q))
                        profile[translated] += atom
        sx += sum(w*Fraction(xs[i],denom) for i,w in enumerate(weights))
        sy += sum(w*Fraction(ys[i],denom) for i,w in enumerate(weights))
        total += sum(weights)
        for diff, value in local.items():
            delta[diff] += Fraction(value,denom)
    # Translation invariance: each individual unordered pair with difference
    # d gets 2/ntaxa times the total coefficient recorded at d.
    assert all(delta[a ^ b] == 0 for a,b in combinations(range(ntaxa),2))
    assert (sx, sy, total) == (k*k+Fraction(k,3), Fraction(4*k,3), k*k+3*k)
    if materialize:
        by_pair = Counter()
        scores = [0,0]
        for q, w in profile.items():
            for edge in combinations(sorted(q[0]+q[1]),2):
                by_pair[edge] += w*(2 if edge in q else -1)
            for j in (0,1):
                scores[j] += w*displayed(q,h,bool(j))
        assert list(scores) == [sx,sy] and not any(by_pair.values())
    print(f'k={k}, {ntaxa} taxa, {direction_count} direction tuples, '
          f'{ntaxa*(ntaxa-1)//2} zero coefficients, X={sx}, Y={sy}, W={total}'
          + (f', {len(profile)} positive resolved atoms enumerated' if materialize else ''))
    return profile


def verify_unit_lift(profile):
    scale = lcm(*(w.denominator for w in profile.values()))
    g = gcd(*(int(scale*w) for w in profile.values()))
    fibers = defaultdict(list)
    for q, w in profile.items():
        fibers[tuple(sorted(q[0]+q[1]))].append((q,int(scale*w)//g))
    m = max(sum(count for _,count in entries) for entries in fibers.values())
    output_sets = set()
    coeff = Counter()
    nrows = 0
    for base, entries in fibers.items():
        offset = 0
        for q, count in entries:
            for c0,c1,c2 in product(range(m), repeat=3):
                for residue in range(offset,offset+count):
                    c3 = (residue-c0-c1-c2) % m
                    colors = (c0,c1,c2,c3)
                    quartet = tuple(m*t+c for t,c in zip(base,colors))
                    assert quartet not in output_sets
                    output_sets.add(quartet)
                    for a,b in combinations(range(4),2):
                        positive = (base[a],base[b]) in q
                        coeff[quartet[a],quartet[b]] += 2 if positive else -1
                    nrows += 1
            offset += count
    assert nrows == m**3*sum(int(scale*w)//g for w in profile.values())
    assert not any(coeff.values())
    print(f'unit lift: {m} colors, {nrows} distinct unit-weight four-sets, '
          f'{len(coeff)} observed pair coefficients all zero')


if __name__ == '__main__':
    verify_unit_lift(verify(1, True))
    verify(2, True)
    verify(3, False)
