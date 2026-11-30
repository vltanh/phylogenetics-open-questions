"""Exact independent checks; every circular subsystem through four taxa."""
import random
from sympy import Matrix, Rational, zeros, ones
from pauplin import (matrices, circular_construction, all_circular_splits,
                    nonnegative_dimension, lift_rowsums, extraction_inverse)


def direct_gamma(n, splits, pairs, R):
    # Literal source double sum; independent of the B*t implementation.
    return Matrix([sum((R[j,k]/2 for y in range(n) if y != x
                        for j,pair in enumerate(pairs) if set(pair)=={x,y}
                        for k in range(len(splits))
                        if (x in side)!=(y in side)), Rational(0))
                   for side in splits for x in range(n)])


def run():
    counts=dict(circular_constructions=0,lifted_vectors=0,exact_nonnegative_faces=0)
    rng=random.Random(20261129)
    cases=[]
    for n in (3,4):
        full=all_circular_splits(n)
        cases += [(n,[s for j,s in enumerate(full) if mask>>j&1])
                  for mask in range(1,1<<len(full))]
    for n in range(5,10):
        full=all_circular_splits(n)
        cases += [(n,rng.sample(full,rng.randrange(1,len(full)+1))) for _ in range(10)]
    for n,splits in cases:
        out=circular_construction(n,splits)
        M,B,R,t=(out[k] for k in ('M','B','R','t'))
        Rexplicit=extraction_inverse(n,splits,out['pairs'])
        assert M*Rexplicit==Matrix.eye(M.rows)
        Rlift=lift_rowsums(M,Rexplicit,t)
        assert direct_gamma(n,splits,out['pairs'],Rlift)==out['gamma']
        assert out['gamma']==direct_gamma(n,splits,out['pairs'],R)
        null=M.nullspace()
        C=Matrix.hstack(*(B*v for v in null)) if null else zeros(B.rows,0)
        assert C.rank()==B.rank()-M.rows
        for v in null[:2]:
            target=t+Rational(2,3)*v
            R2=lift_rowsums(M,R,target,len(splits)-1)
            assert direct_gamma(n,splits,out['pairs'],R2)==B*target
            counts['lifted_vectors']+=1
        counts['circular_constructions']+=1
        if n<=4:
            dim,forced,witness=nonnegative_dimension(M,B,t)
            assert 0<=dim<=out['affine_dimension']
            assert M*witness==ones(M.rows,1)
            counts['exact_nonnegative_faces']+=1
    for n in range(3,8):
        out=circular_construction(n,all_circular_splits(n))
        assert out['affine_dimension']==0
    splits=[{0},{1},{2},{3},{0,1}]
    out=circular_construction(4,splits)
    d,_,_=nonnegative_dimension(out['M'],out['B'],out['t'])
    assert out['affine_dimension']==d==1
    splits=[s for s in all_circular_splits(5) if s!=frozenset({0,1})]
    out=circular_construction(5,splits)
    d,_,_=nonnegative_dimension(out['M'],out['B'],out['t'])
    assert out['affine_dimension']==1 and d==0
    for n in range(3,8):
        splits=[{i} for i in range(n)]
        pairs,M,B=matrices(n,splits)
        assert B.rank()==len(pairs)
        assert B.rank()-M.rows==n*(n-1)//2-n
    print(counts)
    print('All exact rational checks passed.')

if __name__=='__main__': run()
