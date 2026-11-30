#!/usr/bin/env python3
"""Exact Johnson-family checks. Standard library only; never invokes Lean.
Symbolic polynomial multiplication checks the uniform inverse certificate.
Independent adjacent-transposition orbits and literal hidden-state sums check
m=6,7,8, all three rooted binary three-leaf topologies and positive interpolation.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations, product
from collections import deque
import ast
import json
import re

ROOT = Path(__file__).resolve().parents[1]


def trim(p):
    p = list(map(F, p))
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return tuple(p)


def add(a, b):
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))])


def mul(a, b):
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c)


def neg(a):
    return tuple(-x for x in a)


def poly(text, variable='m', replacement=(0, 1)):
    def visit(n):
        if isinstance(n, ast.Constant) and isinstance(n.value, int):
            return (F(n.value),)
        if isinstance(n, ast.Name) and n.id == variable:
            return tuple(map(F, replacement))
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return neg(visit(n.operand))
        if isinstance(n, ast.BinOp):
            a, b = visit(n.left), visit(n.right)
            if isinstance(n.op, ast.Add): return add(a, b)
            if isinstance(n.op, ast.Sub): return add(a, neg(b))
            if isinstance(n.op, ast.Mult): return mul(a, b)
            if isinstance(n.op, ast.Div):
                assert len(b) == 1 and b[0] != 0
                return tuple(x / b[0] for x in a)
            if isinstance(n.op, ast.Pow):
                assert len(b) == 1 and b[0].denominator == 1 and b[0] >= 0
                out = (F(1),)
                for _ in range(int(b[0])): out = mul(out, a)
                return out
        raise ValueError(ast.dump(n))
    return trim(visit(ast.parse(text.replace('^', '**'), mode='eval').body))


def evaluate(p, x):
    out = F(0)
    for a in reversed(p): out = out*x + a
    return out


def rank(rows):
    a = [list(map(F, row)) for row in rows]
    r = 0
    for c in range(len(a[0])):
        pivot = next((j for j in range(r, len(a)) if a[j][c]), None)
        if pivot is None: continue
        a[r], a[pivot] = a[pivot], a[r]
        d = a[r][c]
        a[r] = [x/d for x in a[r]]
        for j in range(len(a)):
            if j == r: continue
            d = a[j][c]
            a[j] = [x-d*y for x, y in zip(a[j], a[r])]
        r += 1
        if r == len(a): break
    return r


def triple_orbits(m, states):
    index = {s: i for i, s in enumerate(states)}
    perms = []
    for a in range(m-1):
        def swap(v): return a+1 if v == a else a if v == a+1 else v
        perms.append([index[frozenset(map(swap, s))] for s in states])
    unseen = set(product(range(len(states)), repeat=3))
    orbits = []
    while unseen:
        start = min(unseen)
        unseen.remove(start)
        seen = {start}
        queue = deque([start])
        while queue:
            x = queue.popleft()
            for p in perms:
                y = tuple(p[i] for i in x)
                if y not in seen:
                    seen.add(y); unseen.remove(y); queue.append(y)
        orbits.append(seen)
    return orbits


def leh_table(path, name, next_marker):
    text = path.read_text().split('def '+name, 1)[1].split(next_marker, 1)[0]
    body = text.split(':=', 1)[1].strip().replace('![', '[')
    return ast.literal_eval(body)


def main():
    cert = json.loads((ROOT / 'checks/johnson-certificate.json').read_text())
    reps = [[frozenset(e) for e in row] for row in cert['representatives']]
    cols = [tuple(t) for t in cert['columns']]
    assert cols == list(product(range(3), repeat=3))
    hidden6 = list(map(frozenset, combinations(range(6), 2)))
    A = [[sum(all(len(h & rep[i]) == t[i] for i in range(3)) for h in hidden6)
          for t in cols] for rep in reps]
    B = [[sum(all(int(a in rep[i]) == t[i] for i in range(3)) for a in range(6))
          for t in cols] for rep in reps]
    table_file = ROOT / 'lean/YoungMixtures/JohnsonTable.lean'
    assert leh_table(table_file, 'internalCounts', 'def mixedCounts') == A
    assert leh_table(table_file, 'mixedCounts', '/-- These finite sums') == B
    matrix = [[poly(e) for e in row] for row in cert['matrix']]
    m6 = (-6, 1)
    outside = tuple(x / 2 for x in mul(m6, (-7, 1)))
    for r in range(16):
        for t in range(27):
            expected = add((A[r][t],), mul(m6, (B[r][t],)))
            if t == 0: expected = add(expected, outside)
            assert matrix[r][t] == expected
    weights = list(map(int, cert['kernel'][0]))
    assert weights == [0,0,0,0,0,0,-1,1,1,-1,0,1,-1,0,-1,1]
    for t in range(27):
        out = (F(0),)
        for r in range(16): out = add(out, mul((weights[r],), matrix[r][t]))
        assert out == (0,)
    piv = cert['pivot_columns']
    assert cert['pivot_rows'] == list(range(15))
    M = [[matrix[r][t] for t in piv] for r in range(15)]
    C = [[poly(e) for e in row] for row in cert['inverse_certificate']]
    D = poly(cert['denominator'])
    for i in range(15):
        for j in range(15):
            out = (F(0),)
            for k in range(15): out = add(out, mul(C[i][k], M[k][j]))
            assert out == (D if i == j else (0,))
    inv_src = (ROOT / 'lean/YoungMixtures/JohnsonInverse.lean').read_text()
    body = inv_src.split('def inverseNumerator', 1)[1].split('/-- The certificate', 1)[0]
    body = body.split(':=', 1)[1].strip()
    entries = re.findall(r'!\[([^\[\]]+)\]', body)
    assert len(entries) == 15
    for i, row in enumerate(entries):
        values = [poly(e.strip(), variable='z') for e in row.split(',')]
        assert values == [poly(e, replacement=(6,1)) for e in cert['inverse_certificate'][i]]
    cases = []
    total_binary = total_positive = total_interp = total_words = 0
    for m in (6,7,8):
        states = list(map(frozenset, combinations(range(m), 2)))
        n = len(states)
        index = {s:i for i,s in enumerate(states)}
        R = [tuple(index[e] for e in rep) for rep in reps]
        ov = [[len(a&b) for b in states] for a in states]
        orbits = triple_orbits(m, states)
        assert len(orbits) == 16
        assert all(sum(r in o for o in orbits) == 1 for r in R)
        assert len({next(j for j,o in enumerate(orbits) if r in o) for r in R}) == 16
        table = [[sum(all(ov[h][x[i]] == t[i] for i in range(3)) for h in range(n))
                  for t in cols] for x in R]
        assert table == [[evaluate(e,m) for e in row] for row in matrix]
        assert rank(table) == 15
        for t in range(27): assert sum(weights[r]*table[r][t] for r in range(16)) == 0
        # Literal hidden-state sum at a binary root and its rerooted star.
        Ws = [(1,2,3),(2,4,1),(3,1,5),(4,2,1)]
        mats = [[[w[ov[a][b]] for b in range(n)] for a in range(n)] for w in Ws]
        C0,D0,E0,F0 = mats
        Q = [[sum(C0[r][s]*D0[r][a] for r in range(n)) for a in range(n)] for s in range(n)]
        for x in R:
            for lone in range(3):
                j,k = [i for i in range(3) if i != lone]
                actual = sum(2*C0[r][s]*D0[r][x[lone]]*E0[s][x[j]]*F0[s][x[k]]
                             for r in range(n) for s in range(n))
                reduced = sum(2*Q[s][x[lone]]*E0[s][x[j]]*F0[s][x[k]] for s in range(n))
                assert actual == reduced
                total_binary += 1
        # Five actual positive stochastic stars interpolate each normalized orbital star.
        nodes = [F(i,6) for i in range(1,6)]
        lagrange = []
        for i,e in enumerate(nodes):
            c = F(1)
            for j,f in enumerate(nodes):
                if i != j: c *= -f/(e-f)
            lagrange.append(c)
        valencies = [sum(v==r for v in ov[0]) for r in range(3)]
        assert all(sum(v==r for v in row)==valencies[r] for row in ov for r in range(3))
        for t,typ in enumerate(cols):
            boundary = [[F(table[r][t], n*valencies[typ[0]]*valencies[typ[1]]*valencies[typ[2]])
                         for r in range(16)]][0]
            positive_values = []
            for e in nodes:
                matrices = [[[((1-e)*F(int(ov[a][b]==r),valencies[r])+e/F(n))
                              for b in range(n)] for a in range(n)] for r in typ]
                assert all(v > 0 for mat in matrices for row in mat for v in row)
                assert all(sum(row)==1 for mat in matrices for row in mat)
                values = [sum(F(1,n)*matrices[0][h][x[0]]*matrices[1][h][x[1]]*
                              matrices[2][h][x[2]] for h in range(n)) for x in R]
                positive_values.append(values)
                total_positive += 1
            for r in range(16):
                assert sum(lagrange[j]*positive_values[j][r] for j in range(5)) == boundary[r]
                total_interp += 1
        tri_orbit = next(o for o in orbits if R[6] in o)
        denominator = n**3 + len(tri_orbit)
        values = [F(1+int(r in tri_orbit), denominator) for r in R]
        assert all(v>0 for v in values)
        assert sum(weights[r]*values[r] for r in range(16)) == -F(1,denominator)
        assert sum(F(1+int(x in tri_orbit), denominator) for o in orbits for x in o) == 1
        total_words += n**3
        cases.append({'ground_symbols':m,'states':n,'orbits':16,'star_rank':15,
                      'word_count':n**3,'triangle_orbit_size':len(tri_orbit),
                      'normalized_witness_relation':str(-F(1,denominator))})
    result = {'status':'passed','symbolic_domain':'Q[m]; all m>=6 covered by exact polynomial certificate',
              'table_polynomials':432,'annihilator_polynomials':27,'inverse_product_entries':225,
              'lean_certificate_data':'matched exactly; Lean not run',
              'counts':{'orbit_words':total_words,'binary_tree_coordinates':total_binary,
                        'positive_models':total_positive,'interpolation_coordinates':total_interp},
              'cases':cases}
    (ROOT/'checks/johnson-results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__': main()
