#!/usr/bin/env python3
"""Independent exact checks from literal adjacency graphs; no Lean invocation.

The universal theorems are proved in the draft, not inferred from random tests.
Only the Python standard library is required. All arithmetic is rational.
"""
from ast import parse, Constant, BinOp, Add, Sub, Mult, UnaryOp, USub, Subscript, Name
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
import random
import re

ROOT = Path(__file__).resolve().parents[1]
CAT6 = [(0,-1),(1,-1),(2,-2),(3,-3),(4,-4),(5,-4),(-1,-2),(-2,-3),(-3,-4)]
BAL6 = [(0,-1),(1,-1),(2,-2),(3,-2),(4,-3),(5,-3),(-1,-4),(-2,-4),(-3,-4)]
CAT7 = [(0,-1),(1,-1),(2,-2),(3,-3),(4,-4),(5,-5),(6,-5),(-1,-2),(-2,-3),(-3,-4),(-4,-5)]
BASE = list(map(F,[1,1,12,12,1,1,1,1,1]))
DIRECTION = list(map(F,[-25,-25,15,33,29,29,0,2,4]))
PROFILE = list(map(F,['2/29','2/19','2/19','1/5','1/5','3/5','1/15','1/15','1/5','2/19','1/15','1/15','1/5','2/19','2/29']))


def quartet_rows(edges, n):
    """Derive I and P coefficients by cutting every actual tree edge."""
    sides = []
    for k, (a,b) in enumerate(edges):
        adjacency = {}
        for j, (u,v) in enumerate(edges):
            if j == k:
                continue
            adjacency.setdefault(u, []).append(v)
            adjacency.setdefault(v, []).append(u)
        seen, stack = {a}, [a]
        while stack:
            for v in adjacency.get(stack.pop(), []):
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        assert b not in seen
        sides.append(seen.intersection(range(n)))
    rows = []
    for quartet in combinations(range(n), 4):
        q = set(quartet)
        I = [F(len(q & side) == 2) for side in sides]
        P = [F(len(q & side) in (1,3)) for side in sides]
        splits = {tuple(sorted((tuple(sorted(q & side)),tuple(sorted(q-side)))))
                  for side in sides if len(q & side) == 2}
        assert len(splits) == 1, (quartet, splits)
        rows.append((quartet, I, P, next(iter(splits))))
    return rows


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def weights(rows, lengths):
    return [2*dot(I,lengths)/(dot(P,lengths)+2*dot(I,lengths)) for _,I,P,_ in rows]


def matrix(rows, lengths):
    return [[dot(I,lengths)*p-dot(P,lengths)*i for i,p in zip(I,P)] for _,I,P,_ in rows]


def rank(A):
    A = [list(map(F,row)) for row in A]
    r = 0
    for c in range(len(A[0])):
        pivot = next((j for j in range(r,len(A)) if A[j][c]), None)
        if pivot is None:
            continue
        A[r],A[pivot] = A[pivot],A[r]
        p = A[r][c]
        A[r] = [x/p for x in A[r]]
        for j in range(len(A)):
            if j != r and A[j][c]:
                p = A[j][c]
                A[j] = [x-p*y for x,y in zip(A[j],A[r])]
        r += 1
    return r


def eval_expr(node, x):
    if isinstance(node, Constant) and isinstance(node.value, int):
        return F(node.value)
    if isinstance(node, Subscript) and isinstance(node.value, Name) and node.value.id=='x':
        return x[node.slice.value]
    if isinstance(node, UnaryOp) and isinstance(node.op, USub):
        return -eval_expr(node.operand,x)
    if isinstance(node, BinOp):
        a,b = eval_expr(node.left,x),eval_expr(node.right,x)
        if isinstance(node.op, Add): return a+b
        if isinstance(node.op, Sub): return a-b
        if isinstance(node.op, Mult): return a*b
    raise ValueError(f'Unexpected expression {node!r}')


def lean_rows(file, definition, size):
    source = file.read_text()
    match = re.search(r'def '+definition+r'\b.*?:=\s*!\[(.*?)\]', source, re.S)
    assert match, definition
    expressions = [parse(re.sub(r'l\s+(\d+)',r'x[\1]',s.strip()),mode='eval').body
                   for s in match[1].split(',')]
    basis = [[F(i==j) for i in range(size)] for j in range(size)]
    return [[eval_expr(expr,e) for e in basis] for expr in expressions]


def main():
    cat,bal,seven = quartet_rows(CAT6,6),quartet_rows(BAL6,6),quartet_rows(CAT7,7)
    definitions=ROOT/'lean/WeightedFit/Defs.lean'
    geometry=ROOT/'lean/WeightedFit/Geometry.lean'
    for rows,file,prefix,size in [(cat,definitions,'cat',9),(bal,definitions,'bal',9),(seven,geometry,'catSeven',11)]:
        assert lean_rows(file,prefix+'I',size)==[row[1] for row in rows]
        assert lean_rows(file,prefix+'P',size)==[row[2] for row in rows]
    assert weights(cat,BASE)==PROFILE
    M=matrix(cat,BASE)
    assert rank(M)==7
    assert all(dot(row,BASE)==dot(row,DIRECTION)==0 for row in M)
    # Exact affine identity for the entire interval, checked coefficient by coefficient.
    for (_,I,P,_), w in zip(cat,PROFILE):
        assert 2*dot(I,BASE)==w*(dot(P,BASE)+2*dot(I,BASE))
        assert 2*dot(I,DIRECTION)==w*(dot(P,DIRECTION)+2*dot(I,DIRECTION))
    for t in [F(-1,30),F(-1,100),F(0),F(1,100),F(1,26)]:
        lengths=[a+t*b for a,b in zip(BASE,DIRECTION)]
        assert all(x>0 for x in lengths)
        assert weights(cat,lengths)==PROFILE
        assert lengths[6]==1
        assert lengths[7]==1+2*t
        assert sum(2*u*v for u,v in zip(PROFILE,weights(cat,lengths)))/sum(u*u+v*v for u,v in zip(PROFILE,weights(cat,lengths)))==1
    for t in [F(-1,29),F(1,25)]:
        assert min(a+t*b for a,b in zip(BASE,DIRECTION))==0
    rng=random.Random(270631)
    trials=64
    for rows,size in [(bal,9),(seven,11)]:
        assert rank(matrix(rows,[F(1)]*size))==size-1
        for _ in range(trials):
            lengths=[F(rng.randrange(1,21),rng.randrange(1,9)) for _ in range(size)]
            assert rank(matrix(rows,lengths))==size-1
    # Matched six-caterpillar configurations, including equal end cherries.
    for _ in range(trials):
        a,e,x,y,z=[F(rng.randrange(1,21),rng.randrange(1,9)) for _ in range(5)]
        lengths=[a,a,a+x,e+z,e,e,x,y,z]
        assert rank(matrix(cat,lengths))==8
    output={
        'arithmetic':'exact rational, Python standard library',
        'graph_derived_quartet_table_entries_checked':130,
        'fibre_matrix_rank':7,
        'fibre_dimension_in_edge_space':2,
        'fibre_positive_interval':'(-1/29, 1/25)',
        'fibre_all_parameter_identity':'constant and linear coefficients checked',
        'balanced6_random_positive_rank_checks':trials,
        'caterpillar7_random_positive_rank_checks':trials,
        'matched_caterpillar6_random_positive_rank_checks':trials,
        'lean_compilation':'not run',
        'result':'PASS'}
    print(json.dumps(output,indent=2))

if __name__=='__main__':
    main()
