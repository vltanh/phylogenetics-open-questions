#!/usr/bin/env python3
"""Independent exhaustive rational-word and 15-quartet checks."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"code"))
from six_cycle import rational_candidate
from fractions import Fraction as Q
from itertools import product, combinations
from collections import Counter
import json

INDEX = {"A":(0,2),"B":(0,3),"C":(0,4),"D":(1,3),"E":(1,4),
         "J":(1,5),"G":(2,4),"H":(2,5),"I":(3,5)}

def forward(g, edges):
    F = [[Q(0) for _ in range(6)] for _ in range(6)]
    for weight, pos in ((g, [1,1,2,3,4,5]), (1-g, [5,1,2,3,4,5])):
        for Q4 in combinations(range(6), 4):
            order = sorted(Q4, key=lambda i:(pos[i],i))
            t = Q(1)
            for e in edges[pos[order[1]]-1:pos[order[2]]-1]:
                t *= e
            major = {frozenset(order[:2]),frozenset(order[2:])}
            for i,j in combinations(Q4,2):
                val = weight*((1-2*t/3) if frozenset((i,j)) in major else t/3)
                F[i][j] += val
                F[j][i] += val
    return F

def contrasts(F):
    return {name: F[i][(j+1)%6]+F[(i+1)%6][j]-F[i][j]-F[(i+1)%6][(j+1)%6]
            for name,(i,j) in INDEX.items()}

def candidates(c, roots):
    A,C,D,J,G,I = [c[k] for k in "ACDJGI"]
    R,S = J/D,C/G
    out = []
    for t in roots:
        u,v = ((R+3)*t+12)/(R-5), ((S+3)*t+12)/(S-5)
        if not (0<u<1 and 0<v<1):
            continue
        x1 = (I/D-5-12/u)/(I/D+3)
        x4 = (A/G-5-12/v)/(A/G+3)
        if not (0<x1<1 and 0<x4<1):
            continue
        g = 3*D/(u*(1-x1)*(1-v))
        h = 3*G/(v*(1-u)*(1-x4))
        if 0<g<1 and g+h == 1:
            out.append((g,x1,u,v,x4))
    return out

counts = Counter()
choices = [Q(1,8),Q(1,4),Q(1,2),Q(3,4),Q(7,8)]
for pars in product(choices, repeat=5):
    g,*edges = pars
    u,v = edges[1:3]
    F = forward(g,edges)
    c = contrasts(F)
    assert c["E"] == 0 and all(c[k]>0 for k in "ABCDJGHI")
    assert all(sum(row) == 10 for row in F)
    A = (1-g)*(1-u)*(12+5*v+3*v*edges[3])/3
    C = (1-g)*(1-edges[3])*(12+5*v+3*u*v)/3
    D = g*u*(1-edges[0])*(1-v)/3
    J = g*(1-edges[0])*(12+5*u+3*u*v)/3
    G = (1-g)*v*(1-u)*(1-edges[3])/3
    I = g*(1-v)*(12+5*u+3*edges[0]*u)/3
    assert all(c[k] == val for k,val in zip("ACDJGI",[A,C,D,J,G,I]))
    R,S = J/D,C/G
    t = u*v
    alternate = 144/((R+3)*(S+3)*t)
    assert (R+3)*(S+3)*t*t + (12*(R+S+6)-(R-5)*(S-5))*t+144 == 0
    roots = sorted(set((t,alternate)))
    assert rational_candidate(c) == pars
    answer = candidates(c,roots)
    assert answer == [pars] and forward(answer[0][0],answer[0][1:]) == F
    counts["rational_instances"] += 1
    counts["quadratic_roots"] += len(roots)
    if alternate != t:
        u2 = ((R+3)*alternate+12)/(R-5)
        v2 = ((S+3)*alternate+12)/(S-5)
        assert u2 == 3*(1-v)/(2*v+3) and v2 == 3*(1-u)/(2*u+3)
        assert (u2>u) == (v2>v)
        counts["alternate_middle_pairs"] += 1

print(json.dumps({"status":"PASS","arithmetic":"fractions.Fraction",
                  "full_forward":"literal 15 quartets","counts":dict(counts)},indent=2))
