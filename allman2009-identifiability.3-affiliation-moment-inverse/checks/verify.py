#!/usr/bin/env python3
"""Independent exact-rational checks of the finite affiliation-moment inverse."""
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import json
from recover import recover

count = 0

def checked(h):
    global count
    assert h
    count += 1


def motif(prob, alpha, beta, edges, center=F(0)):
    n = 1 + max(max(e) for e in edges)
    val = F(0)
    for labels in product(range(len(prob)), repeat=n):
        term = F(1)
        for label in labels:
            term *= prob[label]
        for i, j in edges:
            term *= (alpha if labels[i] == labels[j] else beta) - center
        val += term
    return val

MOTIFS = {
    'edge': [(0,1)], 'wedge': [(0,1),(0,2)],
    'triangle': [(0,1),(1,2),(2,0)],
    'star3': [(0,1),(0,2),(0,3)],
    'path3': [(0,1),(1,2),(2,3)],
    'cycle4': [(0,1),(1,2),(2,3),(3,0)]}


def raw_star(prob, a, b, k):
    return sum(pi * (b + (a-b)*pi) ** k for pi in prob)


def data_for(prob, a, b):
    m = {k:motif(prob,a,b,es) for k,es in MOTIFS.items()}
    r = len(set(prob))
    m['stars'] = [raw_star(prob,a,b,k) for k in range(2*r+1)]
    return m


vectors = [list(map(F, z)) for z in [
    ('1/2','1/2'), ('1/3','1/3','1/3'),
    ('1/4','1/4','1/2'), ('1/6','1/6','1/3','1/3'),
    ('1/10','1/10','1/5','1/5','2/5'),
    ('1/7','2/7','4/7'), ('1/10','1/5','3/10','2/5'),
    ('1/8','1/8','1/8','1/8','1/4','1/4')]]
fixtures = 0
for prob in vectors:
    for a,b in [(F(4,5),F(1,5)),(F(1,7),F(6,7)),(F(0),F(1)),
                (F(1),F(0)),(F(501,1000),F(1,2))]:
        m = data_for(prob,a,b)
        answer = recover(m)
        checked(answer['alpha'] == a and answer['beta'] == b)
        checked(answer['distinct_mass_count'] == len(set(prob)))
        co = answer['annihilator_coefficients_ascending']
        checked(answer['groups'] == len(prob))
        numerator = answer['stieltjes_numerator_ascending']
        for x in set(prob):
            checked(sum(c*x**i for i,c in enumerate(co)) == 0)
            B = sum(c*x**i for i,c in enumerate(numerator))
            Ad = sum(i*c*x**(i-1) for i,c in enumerate(co) if i)
            checked(B/(x*Ad) == prob.count(x))
        checked(answer['size_biased_moments'] ==
                [sum(x**(k+1) for x in prob) for k in range(len(m['stars']))])
        delta = a-b
        checked(m['star3']-m['path3'] == b*(m['wedge']-m['edge']**2))
        checked(motif(prob,a,b,MOTIFS['wedge'],b) == delta**2*sum(x**3 for x in prob))
        checked(motif(prob,a,b,MOTIFS['triangle'],b) == delta**3*sum(x**3 for x in prob))
        for center in [F(-1,3), F(0), F(2,7), F(1)]:
            cw = m['wedge']-2*center*m['edge']+center**2
            ct = m['triangle']-3*center*m['wedge']+3*center**2*m['edge']-center**3
            cc = (m['cycle4']-4*center*m['path3']+
                  center**2*(4*m['wedge']+2*m['edge']**2)-
                  4*center**3*m['edge']+center**4)
            checked(cw == motif(prob,a,b,MOTIFS['wedge'],center))
            checked(ct == motif(prob,a,b,MOTIFS['triangle'],center))
            checked(cc == motif(prob,a,b,MOTIFS['cycle4'],center))
        if len(set(prob)) == 1:
            Q = len(prob)
            t3 = motif(prob,a,b,MOTIFS['triangle'],m['edge'])
            t4 = motif(prob,a,b,MOTIFS['cycle4'],m['edge'])
            checked(t3 == (Q-1)*(delta/Q)**3)
            checked(t4 == (Q-1)*(delta/Q)**4)
            checked(answer['uniform_groups'] == Q)
        fixtures += 1

# Completely independent 64-pattern K4 law for a nonuniform repeated-mass fixture.
prob, a, b = vectors[2], F(4,5), F(1,5)
edges = [(i,j) for i in range(4) for j in range(i+1,4)]
law = {}
for pat in product((0,1), repeat=6):
    val = F(0)
    for z in product(range(len(prob)), repeat=4):
        term = F(1)
        for i in z: term *= prob[i]
        for bit,(i,j) in zip(pat,edges):
            rate = a if z[i] == z[j] else b
            term *= rate if bit else 1-rate
        val += term
    law[pat] = val
checked(sum(law.values()) == 1)
checked(all(x>0 for x in law.values()))
for center in [F(0),F(1,3),F(2,3),F(1)]:
    for key in ('wedge','triangle','cycle4'):
        es = [tuple(sorted(e)) for e in MOTIFS[key]]
        calc = F(0)
        for pat,weight in law.items():
            value = F(1)
            for e in es: value *= pat[edges.index(e)]-center
            calc += weight*value
        checked(calc == motif(prob,a,b,MOTIFS[key],center))

example = data_for(vectors[3],F(4,5),F(1,5))
Path(__file__).with_name('example.json').write_text(json.dumps(example, default=str, indent=2)+'\n')
print(json.dumps({'exact_assertions':count,'model_fixtures':fixtures,
                  'complete_four_vertex_law_patterns':len(law)},indent=2))
