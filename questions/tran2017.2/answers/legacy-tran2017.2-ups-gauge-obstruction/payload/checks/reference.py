"""Exact UPS reference under the explicitly declared gap-erasure convention.

Higher UPS is treated as better. The source has inconsistent min/max pseudocode;
this module audits Algorithm 7's numerical objective, not a released executable.
"""
from fractions import Fraction as Q
from functools import lru_cache

class Scores:
    def __init__(self, shift=Q(0)):
        self.shift = Q(shift)
    def sub(self, a, b):
        return Q(1 if a == b else -1) + 2*self.shift
    def left(self, a):
        return -1 + self.shift
    def right(self, b):
        return -1 + self.shift


def rows(cols):
    return tuple(a for a,b in cols if a is not None), tuple(b for a,b in cols if b is not None)


def nw(s, x, y):
    """Standard tabular NW; keeps both directional indel parameters."""
    f = [[Q(0)]*(len(y)+1) for _ in range(len(x)+1)]
    for i,a in enumerate(x,1): f[i][0] = f[i-1][0] + s.left(a)
    for j,b in enumerate(y,1): f[0][j] = f[0][j-1] + s.right(b)
    for i,a in enumerate(x,1):
        for j,b in enumerate(y,1):
            f[i][j] = max(f[i-1][j-1]+s.sub(a,b), f[i-1][j]+s.left(a), f[i][j-1]+s.right(b))
    return f[-1][-1]


def col_score(s,p):
    a,b = p
    if a is None: return Q(0) if b is None else s.right(b)
    if b is None: return s.left(a)
    return s.sub(a,b)


def raw_score(s,cols):
    return sum((col_score(s,p) for p in cols),Q(0))


def partitions(s,cols):
    out=[]
    for i in range(len(cols)):
        out.append(nw(s,*rows(cols[:i]))+nw(s,*rows(cols[i:i+1]))+nw(s,*rows(cols[i+1:])))
    return tuple(out)


def ups(s,cols):
    if not cols: raise ValueError('Source Algorithm 7 requires nonzero alignment length')
    d = nw(s,*rows(cols))
    out=[]
    for q in partitions(s,cols):
        if q > 0:
            # This branch implies d>0 by the concatenation theorem.
            assert d > 0
            out.append(q/d)
        else:
            out.append(Q(0))
    return sum(out,Q(0))/len(cols)


def project(cols):
    return tuple(p for p in cols if p != (None,None))


def partition_deficit(s,cols):
    b=project(cols)
    d=nw(s,*rows(b))
    return sum((d-q for q in partitions(s,b)),Q(0))


def ordinary_regret(s,cols):
    return nw(s,*rows(cols)) - raw_score(s,cols)


@lru_cache(None)
def alignments(x,y):
    if not x and not y: return ((),)
    out=[]
    if x and y: out += [((x[0],y[0]),)+a for a in alignments(x[1:],y[1:])]
    if x: out += [((x[0],None),)+a for a in alignments(x[1:],y)]
    if y: out += [((None,y[0]),)+a for a in alignments(x,y[1:])]
    return tuple(out)


def family_ups(s,msa):
    if len(msa)<2 or not msa[0]: raise ValueError('Require at least two nonempty equal-length rows')
    assert len({len(r) for r in msa}) == 1
    ps=[tuple(zip(msa[i],msa[j])) for i in range(len(msa)) for j in range(i+1,len(msa))]
    return sum((ups(s,p) for p in ps),Q(0))/len(ps)


def decode(*rows_):
    return tuple(zip(*(tuple(None if c=='-' else c for c in r) for r in rows_)))


A=decode('AAA-','-AAA')
B=decode('AAA--','A--AA')

if __name__=='__main__':
    for c in (Q(-9,20),Q(9,20)):
        s=Scores(c)
        print({'gauge':str(c), 'NW':str(nw(s,*rows(A))),
               'UPS(A)':str(ups(s,A)), 'UPS(B)':str(ups(s,B)),
               'deficit(A)':str(partition_deficit(s,A)),
               'deficit(B)':str(partition_deficit(s,B))})
