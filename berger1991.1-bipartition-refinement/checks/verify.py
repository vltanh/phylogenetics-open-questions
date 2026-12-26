#!/usr/bin/env python3
"""Independent exact enumerations of all claims; no Lean compiler is invoked."""
from solve import *
from random import Random
from pathlib import Path
import json

assert len(ALIGNMENTS) == 75
neighbors = {a:tuple(b for b in ALIGNMENTS if move(a,b)) for a in BASIN}
assert len(neighbors[START]) == 27
assert len(set(map(pattern, neighbors[START]))) == 13
assert len(set(map(pattern, ALIGNMENTS))) == 15
cp = set(map(pattern, COMPETITORS))
assert len(cp) == 12
for a in BASIN:
    assert set(map(pattern, neighbors[a])) == cp | {pattern(START)}
assert all(a in neighbors[START] and a not in BASIN for a in COMPETITORS)
assert move(START,BRIDGE) and move(BRIDGE,TARGET)
assert not move(START,TARGET) and not move(REVERSED,TARGET)

cases=0
for w in product(range(-2,3), repeat=6):
    L=score(START,w)
    cone=all(score(c,w)<L for c in COMPETITORS)
    literal=all(b in BASIN or score(b,w)<score(a,w)
                for a in BASIN for b in neighbors[a])
    assert cone == literal
    if cone:
        assert L>0
        assert all(score(a,w)<2*L for a in ALIGNMENTS)
        assert max(score(a,w) for a in ALIGNMENTS) == max(L,score(TARGET,w),score(CROSSED,w))
    cases+=1

family_cases=0
for n in range(2,30):
    r=Fraction(n+1,2*n)
    w=(r,1,-r-1,-r-1,1,r)
    assert all(score(c,w)<score(START,w) for c in COMPETITORS)
    assert max(score(a,w) for a in ALIGNMENTS)==2
    assert score(START,w)/score(TARGET,w)==r
    assert max(score(a,w) for a in neighbors[START] if a not in BASIN)==1
    family_cases+=1

base=(2,3,-5,-5,3,2)
robust_cases=0
for perturbation in product((Fraction(-1,4),Fraction(1,4)),repeat=6):
    w=tuple(x+d for x,d in zip(base,perturbation))
    L=score(START,w)
    assert all(score(c,w)<L for c in COMPETITORS)
    assert L<score(TARGET,w)==max(score(a,w) for a in ALIGNMENTS)
    robust_cases+=1
boundary=(Fraction(5,3),Fraction(10,3),-5,-5,3,Fraction(5,3))
assert max(abs(x-y) for x,y in zip(boundary,base)) == Fraction(1,3)
assert score(COMPETITORS[2],boundary) == score(START,boundary)

shift_checks=0
for g in (Fraction(0),Fraction(1,3),Fraction(1),Fraction(17,2)):
    s=tuple(w-2*g for w in base)
    for a in ALIGNMENTS:
        assert conventional_score(a,s,g)==score(a,base)-12*g
        shift_checks+=1

receipt={
 'literal_alignments':75,'all_unordered_patterns':15,'one_step_neighbors':27,
 'one_step_patterns':13,'integer_weight_vectors':cases,'parameterized_families':family_cases,
 'robust_box_vertices':robust_cases,'conventional_gap_checks':shift_checks,
 'result':'passed','lean_compilation':'not run; proof draft',
 'limitations':'Finite enumeration is exact for four singleton strings. No source-program execution, biological accuracy, or publication priority claim.'}
print(json.dumps(receipt,indent=2))
