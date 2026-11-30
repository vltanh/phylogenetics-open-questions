#!/usr/bin/env python3
"""Exact finite and algebraic checks; these do not substitute for the convexity proof."""
from fractions import Fraction as Q
from itertools import permutations, combinations, product
import json

A = frozenset((frozenset((0, 1)), frozenset((3, 4))))
B = frozenset((frozenset((0, 2)), frozenset((1, 4))))
C = frozenset((frozenset((0, 3)), frozenset((1, 4))))
P_B = (0, 3, 1, 2, 4)
P_C = (0, 3, 2, 1, 4)
REV = (4, 3, 2, 1, 0)
SWAP_B = (4, 1, 3, 2, 0)
PAIRS = tuple(combinations(range(5), 2))


def action(p, shape):
    return frozenset(frozenset(p[i] for i in cherry) for cherry in shape)


def graph_dist(lengths, order=(0, 1, 2, 3, 4)):
    """Independent graph path calculation, with labeled leaves in the specified order."""
    a, b, c, d, e, x, y = lengths
    edges = [(order[0], 5, a), (order[1], 5, b), (5, 6, x),
             (order[2], 6, c), (6, 7, y), (order[3], 7, d), (order[4], 7, e)]
    adj = {i: [] for i in range(8)}
    for i, j, w in edges:
        adj[i].append((j, w)); adj[j].append((i, w))
    out = {}
    for root in range(5):
        stack = [(root, -1, Q(0))]
        while stack:
            i, parent, distance = stack.pop()
            if i < 5:
                out[root, i] = distance
            for j, w in adj[i]:
                if j != parent:
                    stack.append((j, i, distance + w))
    return out


def source_formula(lengths):
    a, b, c, d, e, x, y = lengths
    return dict(zip(PAIRS, (a+b, a+x+c, a+x+y+d, a+x+y+e,
                           b+x+c, b+x+y+d, b+x+y+e,
                           c+y+d, c+y+e, d+e)))


def quartet_resolution(D, leaves):
    a, b, c, d = leaves
    sums = (D[a,b]+D[c,d], D[a,c]+D[b,d], D[a,d]+D[b,c])
    low = min(sums)
    assert sums.count(low) == 1
    high = max(sums)
    assert sums.count(high) == 2
    pairs = (((a,b),(c,d)), ((a,c),(b,d)), ((a,d),(b,c)))
    return frozenset(frozenset(p) for p in pairs[sums.index(low)])


def entry(pi, s, t, corr):
    return pi[s]*pi[t] + ((pi[s] if s == t else 0) - pi[s]*pi[t])*corr


def main():
    all_perms = tuple(permutations(range(5)))
    all_shapes = {action(p, A) for p in all_perms}
    stabilizer = tuple(p for p in all_perms if action(p, A) == A)
    orbit_B = {action(p, B) for p in stabilizer}
    orbit_C = {action(p, C) for p in stabilizer}
    forbidden = {s for s in all_shapes if A.isdisjoint(s)}
    assert len(all_shapes) == 15 and len(stabilizer) == 8
    assert len(orbit_B) == 8 and len(orbit_C) == 2
    assert orbit_B.isdisjoint(orbit_C) and orbit_B | orbit_C == forbidden
    assert len(all_shapes - forbidden - {A}) == 4
    assert action(SWAP_B, A) == B and action(SWAP_B, B) == A
    assert action(P_C, A) == C and action(P_C, C) == A
    assert tuple(P_B[SWAP_B[i]] for i in range(5)) == REV
    assert tuple(REV[P_B[i]] for i in range(5)) == SWAP_B

    path_cases = 0
    fourpoint_cases = 0
    normalization_cases = 0
    for numbers in product((1, 2, 4), repeat=7):
        w = tuple(Q(n, 3) for n in numbers)
        a,b,c,d,e,x,y = w
        D = graph_dist(w)
        assert all(D[i,j] == v for (i,j),v in source_formula(w).items())
        DB = graph_dist(w, (0,2,3,1,4))
        DC = graph_dist(w, (0,3,2,1,4))
        assert all(DB[i,j] == D[P_B[i],P_B[j]] for i,j in PAIRS)
        assert all(DC[i,j] == D[P_C[i],P_C[j]] for i,j in PAIRS)
        DR = graph_dist((e,d,c,b,a,y,x))
        assert all(DR[i,j] == D[REV[i],REV[j]] for i,j in PAIRS)
        path_cases += 40
        # The exact four-point consequences used by each contradiction.
        assert DB[0,3]+DB[2,4] == DB[0,4]+DB[2,3]
        assert DB[0,4]+DB[1,3]-DB[0,3]-DB[1,4] == 2*y
        assert DB[0,1]+DB[2,3] == DB[0,3]+DB[1,2]
        assert DC[0,4]+DC[1,3]-DC[0,3]-DC[1,4] == 2*(x+y)
        assert DC[0,4]+DC[1,2]-DC[0,2]-DC[1,4] == 2*y
        assert DC[1,3]+DC[2,4]-DC[1,4]-DC[2,3] == 2*y
        assert DC[0,4]+DC[2,3]-DC[0,3]-DC[2,4] == 2*x
        assert DC[0,2]+DC[1,3]-DC[0,3]-DC[1,2] == 2*x
        assert DC[0,1]+DC[2,4] == DC[0,4]+DC[1,2]
        assert DC[0,1]+DC[2,3] == DC[1,3]+DC[0,2]
        fourpoint_cases += 10
        k,g = Q(7,3),Q(3,4)
        wn = tuple(Q(1,2)+v/(k*g) for v in w[:5]) + tuple(v/(k*g) for v in w[5:])
        DN = graph_dist(wn)
        assert all(DN[i,j] == 1+D[i,j]/(k*g) for i,j in PAIRS)
        normalization_cases += 10

    # Check all labeled topology profiles separately from the orbit argument.
    unit = (Q(1),)*7
    DA = graph_dist(unit)
    mismatch_histogram = {}
    seen = set()
    for perm in all_perms:
        shape = action(perm, A)
        if shape in seen:
            continue
        seen.add(shape)
        DP = graph_dist(unit, perm)
        mismatches = sum(quartet_resolution(DA,q) != quartet_resolution(DP,q)
                         for q in combinations(range(5),4))
        mismatch_histogram[mismatches] = mismatch_histogram.get(mismatches,0)+1
        assert (mismatches in (4,5)) == (shape in forbidden)
    assert mismatch_histogram == {0:1,2:4,4:8,5:2}

    # Exact polynomial specializations of the analytic lemmas, with no floating point.
    rectangle_cases = 0
    for a,b,c,d in product((Q(1,3),Q(1),Q(5,2),Q(4)), repeat=4):
        delta = (a+c)**2+(b+d)**2-(a+d)**2-(b+c)**2
        assert delta == 2*(a-b)*(c-d)
        assert (delta == 0) == (a == b or c == d)
        assert (delta < 0) == ((a < b and d < c) or (b < a and c < d))
        rectangle_cases += 1
    marginal_cases = 0
    for pi in ((Q(1,2),Q(1,2)), (Q(1,6),Q(1,3),Q(1,2)),
               (Q(1,10),Q(2,10),Q(3,10),Q(4,10))):
        for corr in (Q(-1,2),Q(0),Q(1,3),Q(1),Q(2)):
            for s in range(len(pi)):
                assert sum(entry(pi,s,t,corr) for t in range(len(pi))) == pi[s]
                marginal_cases += 1
    report = dict(status='passed', labeled_topologies=15, source_symmetries=8,
                  forbidden_orbit_sizes=[8,2], quartet_mismatch_histogram=mismatch_histogram,
                  independent_path_identities=path_cases, fourpoint_identities=fourpoint_cases,
                  normalization_identities=normalization_cases,
                  rational_rectangle_cases=rectangle_cases, marginal_identities=marginal_cases,
                  lean_compilation='not run', analytic_proof='paper and source review')
    print(json.dumps(report, indent=2))

if __name__ == '__main__':
    main()
