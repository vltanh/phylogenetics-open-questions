"""Independent exhaustive checks. Requires only standard Python 3."""
from itertools import combinations, product
from fractions import Fraction as Q
from random import Random
import json
from strict_singleton import bad, exact, approximate, tree, witness, branch, graph_reduction

def brute_opt(d):
    n = len(d)
    for k in range(n + 1):
        for K in combinations(range(n), k):
            if bad(d, set(range(n)) - set(K)) is None:
                return k, frozenset(K)
    raise AssertionError()

def run():
    counts = {'exact_matrices': 0, 'strict_subsets': 0,
              'binary_witnesses': 0, 'fpt_budgets': 0,
              'greedy_approximations': 0, 'hardness_graphs': 0}
    rng = Random(20261130)
    tasks = []
    for n in range(2,5):
        pairs = list(combinations(range(n),2))
        for values in product((Q(1),Q(2),Q(3)),repeat=len(pairs)):
            d = [[Q(0) for _ in range(n)] for _ in range(n)]
            for (i,j),v in zip(pairs,values):d[i][j]=d[j][i]=v
            tasks.append(d)
    for n in (5,6,7):
        for trial in range({5:400,6:240,7:80}[n]):
            d = [[Q(0) for _ in range(n)] for _ in range(n)]
            for i,j in combinations(range(n),2):
                d[i][j]=d[j][i]=Q(rng.randrange(1,6),rng.randrange(1,4))
            tasks.append(d)
    for d in tasks:
        n=len(d);counts['exact_matrices']+=1
        k,K=brute_opt(d)
        z,sol=exact(d)
        assert z==k and len(sol)==k and bad(d,set(range(n))-sol) is None
        counts['fpt_budgets']+=1
        for budget in range(n+1):
            found=branch(d,frozenset(range(n)),budget)
            assert (found is not None)==(k<=budget)
            counts['fpt_budgets']+=1
        approx=approximate(d)
        assert len(approx)<=3*k and bad(d,set(range(n))-approx) is None
        counts['greedy_approximations']+=1
        if n<=5:
            for mask in range(1,2**n):
                S=frozenset(i for i in range(n) if mask>>i&1)
                good=bad(d,S) is None
                counts['strict_subsets']+=1
                if good:
                    assert witness(d,S)
                    counts['binary_witnesses']+=1
    for n in range(2,6):
        pairs=list(combinations(range(n),2))
        for bits in product((0,1),repeat=len(pairs)):
            E=frozenset(p for p,b in zip(pairs,bits) if b)
            d=graph_reduction(n,E)
            k,_=exact(d)
            cover=min(sz for sz in range(n+1) if any(
                all(i in C or j in C for i,j in E)
                for C in combinations(range(n),sz)))
            assert k==cover
            counts['hardness_graphs']+=1
    return counts

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
