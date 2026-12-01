#!/usr/bin/env python3
"""Exhaustively audit all local pair categories in the completeness construction.
Six variables suffice for two clauses, and pair types never depend on more.
This is a finite audit of the table, not a proof of arbitrary SAT hardness.
"""
from itertools import product, combinations

def labels(clauses, n):
    yield ("v",)
    yield from (("h", i) for i in range(n))
    yield from (("x", i, b) for i in range(n) for b in (0, 1))
    yield from (("c", j, k) for j in range(len(clauses)) for k in range(3))

def lower(a, b, clauses):
    if a == b:
        return 0
    if a[0] > b[0]:
        a, b = b, a
    typ = a[0] + b[0]
    if typ == "cc":
        return 2 if a[1] == b[1] else 0
    if typ in ("ch", "cv", "hv"):
        return 0
    if typ == "cx":
        return 7 if any(k != a[2] and lit == b[1:] for k,lit in enumerate(clauses[a[1]])) else 9
    if typ == "hh":
        return 2
    if typ == "hx":
        return 6 if a[1] == b[1] else 10
    if typ == "vx":
        return 7
    if typ == "xx":
        return 20 if a[1] == b[1] else 18
    raise AssertionError((a,b))

def placement(a, clauses, assignment, chosen):
    if a[0] == "v":
        return None, 0
    if a[0] == "h":
        return (a[1], 1-assignment[a[1]]), 1
    if a[0] == "x":
        return a[1:], 9 if a[2] == assignment[a[1]] else 11
    _, j, k = a
    t = chosen[j]
    if k == t:
        return None, 0
    ell = 3-k-t
    return clauses[j][ell], 2

def distance(a, b):
    r, x = a
    s, y = b
    return abs(x-y) if r == s else x+y

def audit():
    # Literal ray flips and variable permutations reduce to all-true
    # assignments, and the first clause on variables 0,1,2. The
    # second can overlap it in 0,1,2,3 variables. Order within a clause
    # is irrelevant (all true choices and all point pairs are checked).
    n = 6
    assignment = (1,)*n
    checked = 0
    for bs in product((0,1), repeat=3):
        if not any(bs):
            continue
        c0 = tuple(zip(range(3), bs))
        for vs in combinations(range(n),3):
            for cs in product((0,1),repeat=3):
                if not any(cs):
                    continue
                clauses = (c0,tuple(zip(vs,cs)))
                labs = list(labels(clauses,n))
                for chosen in product([k for k,b in enumerate(bs) if b],
                                      [k for k,b in enumerate(cs) if b]):
                    pos = {a:placement(a,clauses,assignment,chosen) for a in labs}
                    for a,b in combinations(labs,2):
                        L = lower(a,b,clauses)
                        T = distance(pos[a],pos[b])
                        assert L <= T <= L+4, (clauses,chosen,a,b,L,T)
                        checked += 1
    print(f"PASS: {checked} pair checks")

if __name__ == "__main__":
    audit()
