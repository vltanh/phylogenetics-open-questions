"""Construct ternary alignment-cell tables for a finite width-three CNF formula."""
from itertools import product


def ternary_regions(n, clauses):
    # Two anchors, followed by a complementary pair of coordinates per variable.
    width = 2 + 2*n
    lo, hi = 0, 1
    tables = {}

    def table(indices, relation):
        rows = tuple(sorted(set(indices)))
        allowed = set()
        for bits in product((0,1), repeat=len(rows)):
            value = dict(zip(rows,bits))
            if relation(*(value[i] for i in indices)):
                allowed.add(bits)
        if rows in tables:
            tables[rows].intersection_update(allowed)
        else:
            tables[rows] = allowed

    def wire(lit):
        var, positive = lit
        if not (0 <= var < n and isinstance(positive,bool)):
            raise ValueError('literal outside the named Boolean variables')
        return 2 + 2*var + int(not positive)

    for i in range(width):
        table((lo,i),lambda a,b: not a or b)
        table((i,hi),lambda a,b: not a or b)
    for v in range(n):
        p,q = wire((v,True)),wire((v,False))
        table((hi,p,q),lambda a,b,c: not a or b or c)
        table((p,q,lo),lambda a,b,c: not a or not b or c)
    for a,b,c in clauses:
        table((wire((a[0],not a[1])),wire(b),wire(c)),lambda neg_a,b,c: not neg_a or b or c)
    return width,tables


def admissible(mask, tables):
    return all(tuple(mask[i] for i in rows) in table for rows,table in tables.items())


def encode(assignment):
    return (0,1) + tuple(b for v in assignment for b in (v,1-v))
