"""Independent exact integer checks of actual stationary star distributions.

Modular rank supplies a rigorous lower bound on rational rank. Singleton
marginal constraints (and the binary flip constraints) supply the upper bound.
No generated result is used as a premise of the general mathematical proof.
"""
from itertools import product
from math import prod
import json

PRIME = 1000000007

def modular_rank(rows):
    pivots = {}
    for raw in rows:
        row = [x % PRIME for x in raw]
        for j in range(len(row)):
            if not row[j]:
                continue
            if j in pivots:
                a = row[j]
                row = [(x-a*y) % PRIME for x,y in zip(row,pivots[j])]
            else:
                inv = pow(row[j], PRIME-2, PRIME)
                pivots[j] = [(x*inv) % PRIME for x in row]
                break
    return len(pivots)

def star_vectors(weights, n):
    k, W = len(weights), sum(weights)
    states = list(product(range(k), repeat=n))
    a = next((i for i,w in enumerate(weights) if 2*w != W), 0)
    D = 4*W*W
    base = [[4*W*w for w in weights] for _ in weights]
    mats = [base]
    for j in range(1,k):
        v = [-1]+[int(s==j) for s in range(1,k)]
        mat = [[4*W*weights[s]+(int(r==a)*W-weights[a])*v[s]
                for s in range(k)] for r in range(k)]
        assert all(x>0 for row in mat for x in row)
        assert all(sum(row)==D for row in mat)
        assert all(sum(weights[r]*mat[r][s] for r in range(k))==weights[s]*D
                   for s in range(k))
        mats.append(mat)
    denominator = W*D**n
    out=[]
    for choices in product(range(k), repeat=n):
        vals=[sum(weights[r]*prod(mats[choices[i]][r][s[i]] for i in range(n))
                  for r in range(k)) for s in states]
        assert all(x>0 for x in vals)
        assert sum(vals)==denominator
        for i in range(n):
            for s in range(k):
                assert sum(v for state,v in zip(states,vals) if state[i]==s)==denominator*weights[s]//W
        if k==2 and weights[0]==weights[1]:
            mapping=dict(zip(states,vals))
            assert all(mapping[s]==mapping[tuple(1-x for x in s)] for s in states)
        out.append(vals)
    return out

def main():
    results=[]
    for weights,n in [([1,1],5),([1,2],5),([1,1,1],3),([1,1,2],3),([1,1,1,1],3),([1,2,3,4],3)]:
        rows=star_vectors(weights,n)
        rank=modular_rank(rows)
        k=len(weights)
        expected=2**(n-1) if k==2 and weights[0]==weights[1] else k**n-n*(k-1)
        assert rank==expected, (weights,n,rank,expected)
        results.append(dict(weights=weights,taxa=n,star_distributions=len(rows),rational_rank=rank,
                            affine_dimension=rank-1,rank_certificate_prime=PRIME))
    variable=[]
    for k,n in [(2,4),(3,3),(4,3)]:
        rows=[]
        for a in range(k):
            rows.extend(star_vectors([1+int(a==b) for b in range(k)],n))
        rank=modular_rank(rows)
        expected=k**n-(n-1)*(k-1)
        assert rank==expected, (k,n,rank,expected)
        variable.append(dict(states=k,taxa=n,star_distributions=len(rows),
                             rational_rank=rank,affine_dimension=rank-1,
                             rank_certificate_prime=PRIME))
    print(json.dumps({'status':'passed','fixed_composition_cases':results,
                      'variable_composition_cases':variable},indent=2))

if __name__=='__main__':
    main()
