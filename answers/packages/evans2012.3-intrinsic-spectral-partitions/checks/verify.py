#!/usr/bin/env python3
"""Exact independent arithmetic checks; does not execute or certify Lean."""
from fractions import Fraction as F
from itertools import product
from spectral import *


def main():
    pairs=0; unstable=0
    points=[p for p in product(range(-3,4),repeat=2) if p!=(0,0)]
    for x,y in product(points,repeat=2):
        cert=pair_certificate(x,y); pairs+=1
        cross=x[0]*y[1]-x[1]*y[0]
        expected=dot(x,y)*cross==0
        assert cert['stable']==expected
        unstable+=not expected
    print(f'rank-two: {pairs} pairs; {unstable} pairs have exact opposite witness frames')
    h=[[F(i==j)-F(1,4) for j in range(4)] for i in range(4)]
    assert gram(V)==gram(W)==h
    assert sign_partition(V)==[[0,1,2,3]]
    assert sign_partition(W)==[[0,1],[2,3]]
    assert intrinsic_partition(V)==intrinsic_partition(W)==[[0],[1],[2],[3]]
    base=star_reads(V,F(0)); assert base==star_reads(W,F(0))
    edges=[('root',i,F(1)) for i in range(4)]
    for t in [F(0),F(1,10),F(1,100),F(1,1000),F(1,1000000)]:
        for b in [V,W]:
            reads=star_reads(b,t)
            assert all(p>0 for read in reads for p in read.values())
            assert all(sum(read.values(),F(0))==1 for read in reads)
            assert all(abs(reads[i][j]-base[i][j])<=t for i,j in product(range(4),repeat=2))
            lengths,kernel=tree_covariance(edges,reads,2,2)
            ev=[(1+k*t)**2/F(256) for k in range(3)]
            assert check_positive_spectrum(lengths,kernel,b,ev)
            if t: assert ev[0]<ev[1]<ev[2]
            assert intrinsic_partition(select_complete_blocks(b,ev,3))==[[0],[1],[2],[3]]
            if not t:
                try: select_complete_blocks(b,ev,2)
                except ValueError: pass
                else: raise AssertionError('tie cutoff not rejected')
    print('star: 10 valid positive read datasets, exact covariance/eigensystem reconstruction')
    # Tree processing beyond the star: asymmetric lengths, internal atoms,
    # and deterministic root placements. Verify source covariance independently.
    edges2=[('root','a',F(2)),('root','b',F(3)),('a','c',F(5))]
    reads2=[{'c':F(1)}, {'a':F(1)}, {'b':F(1,2),'root':F(1,2)}, {'root':F(1)}]
    lengths,kernel=tree_covariance(edges2,reads2,2,2)
    rows=[[F(1),0,F(1)],[F(1),0,0],[0,F(1,2),0],[0,0,0]]
    mean=[sum(c,F(0))/4 for c in zip(*rows)]
    expected=[[sum(((row[i]-mean[i])*(row[j]-mean[j]) for row in rows),F(0))/4
               for j in range(3)] for i in range(3)]
    assert kernel==expected and lengths==[2,3,5]
    # A malformed spectrum must not be accepted.
    bad=[r[:] for r in V]; bad[0][0]+=F(1,100)
    try: check_positive_spectrum([1]*4,h,bad,[1]*3)
    except ValueError: pass
    else: raise AssertionError('invalid certificate accepted')
    print('general tree input and rejection checks passed; all arithmetic exact')

if __name__=='__main__': main()
