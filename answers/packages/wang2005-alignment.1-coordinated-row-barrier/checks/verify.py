#!/usr/bin/env python3
"""Independent literal-column enumeration of every equality pattern on <=7 rows.

We enumerate set partitions, including arbitrary new columns. Every choice of two
distinct frozen-column labels is tested. Reordering columns does not affect the
one-residue pair score, so this covers all alignment widths and all column orders.
The checker scores each column directly.
"""
from __future__ import annotations
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import json
from solver import optimum


def partitions(n):
    if n == 0:
        yield ()
        return
    def visit(row, maximum):
        if len(row) == n:
            yield tuple(row)
        else:
            for value in range(maximum+2):
                yield from visit(row+[value],max(maximum,value))
    yield from visit([0],0)


def literal_score(p, pos, g, d):
    width=max(pos,default=-1)+1
    rows=[]
    for i, place in enumerate(pos):
        row=[None]*width
        row[place]="A" if i<p else "B"
        rows.append(row)
    result=Q(0)
    for i,j in combinations(range(len(pos)),2):
        for x,y in zip(rows[i],rows[j]):
            if x==y:
                continue
            result += g if x is None or y is None else d
    return result


def run():
    counts={"partitions":0,"anchor_cases":0,"literal_scores":0,"budget_optima":0,
            "metric_triangles":0,"integer_families":0}
    regimes=[(Q(1),Q(1)),(Q(2),Q(1)),(Q(1),Q(2)),(Q(3,2),Q(1,2))]
    for g,d in regimes:
        for x,y,z in product([None,"A","B"], repeat=3):
            def distance(a,b): return Q(0) if a==b else g if a is None or b is None else d
            assert distance(x,z)<=distance(x,y)+distance(y,z)
            counts["metric_triangles"]+=1
    regimes += [(Q(0),Q(0)), (Q(0),Q(-1)), (Q(1),Q(-1,3)), (Q(1,2),Q(0))]
    for n in range(2,8):
        for p in range(1,n//2+1):
            q=n-p
            best=[[None]*(p+1) for _ in regimes]
            for pos in partitions(n):
                counts["partitions"]+=1
                labels=range(max(pos)+2)  # one unused anchor suffices
                raw=[literal_score(p,pos,g,d) for g,d in regimes]
                counts["literal_scores"]+=len(regimes)
                for c,e in product(labels, repeat=2):
                    if c==e: continue
                    x=sum(z!=c for z in pos[:p])
                    y=sum(z!=e for z in pos[p:])
                    t=x+y
                    u=p-x; v=q-y
                    sa=sum(pos[i]!=pos[j] for i,j in product(range(p),repeat=2))
                    sb=sum(pos[p+i]!=pos[p+j] for i,j in product(range(q),repeat=2))
                    matches=sum(pos[i]==pos[p+j] for i,j in product(range(p),range(q)))
                    assert sa>=2*x*u and sb>=2*y*v
                    assert matches<=x*q+u*y
                    counts["anchor_cases"]+=1
                    for j,(g,d) in enumerate(regimes):
                        base=2*g*p*q
                        D=2*g*p-(2*g-d)*q
                        assert raw[j]>=base+t*(D-2*g*t)
                        if t<=p:
                            for k in range(t,p+1):
                                if best[j][k] is None or raw[j]<best[j][k]: best[j][k]=raw[j]
            for j,(g,d) in enumerate(regimes):
                first = next((k for k in range(1,p+1) if best[j][k] < best[j][0]), None)
                for k in range(p+2):
                    answer=optimum(p,q,g,d,k)
                    expected=Q(answer["optimum"])
                    assert best[j][min(k,p)]==expected,(p,q,g,d,k,expected)
                    assert answer["first_improving_budget"]==first
                    assert answer["metric"]==(g > 0 and d > 0)
                    full = optimum(p,q,g,d,k,3)
                    rows = full["A_rows"] + full["B_rows"]
                    assert all(row.replace("-", "")==("A" if i<p else "B")*3
                               for i,row in enumerate(rows))
                    assert all(set(col)!={"-"} for col in zip(*rows, strict=True))
                    cost = sum(g if "-" in (a,b) else d for col in zip(*rows)
                               for a,b in combinations(col,2) if a!=b)
                    assert cost==3*expected==Q(full["optimum"])
                    witness=answer["A_positions"]+answer["B_positions"]
                    assert literal_score(p,witness,g,d)==expected
                    assert answer["changed_rows"]<=k
                    counts["budget_optima"]+=1
    for G in range(1,6):
        for k in range(1,9):
            N=2*G*k+1
            base=Q(2*G*N*N)
            merged=literal_score(N,[1]*(2*N),Q(G),Q(1))
            assert merged==N*N and base/merged==2*G
            for r in range(1,k+1):
                pos=[1]*r+[0]*(N-r)+[1]*N
                assert literal_score(N,pos,Q(G),Q(1))==base+r*(N-2*G*r)>base
            counts["integer_families"]+=1
    result={"status":"passed","checks":counts,
            "scope":"exact finite alignments, scores and escape thresholds"}
    (Path(__file__).parent/"verification.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__=="__main__": run()
