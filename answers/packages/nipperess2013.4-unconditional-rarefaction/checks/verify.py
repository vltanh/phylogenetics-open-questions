#!/usr/bin/env python3
"""Independent exact enumeration of labelled subsets AND fresh iid samples."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from estimator import pair_avoidance, nested_pair_avoidance, mean_pd, covariance_estimate


def pd_direct(obs, edges, positions):
    return sum((F(length) for cut, length in edges if any(obs[i] in cut for i in positions)), F())


def subset_mean(obs, edges, m):
    values = [pd_direct(obs, edges, s) for s in combinations(range(len(obs)), m)]
    return sum(values, F())/len(values)


def pair_direct(n, a, b, m, k):
    ok = total = 0
    universe = frozenset(range(n))
    for s0 in combinations(range(n), m):
        s = frozenset(s0)
        for t0 in combinations(universe-s, k):
            t = frozenset(t0)
            total += 1
            ok += not (s & a) and not (t & b)
    return F(ok, total)


def check_pair_tables():
    count = nested = 0
    for n in range(7):
        # All four-cell count configurations, sufficient up to relabelling.
        for both in range(n+1):
            for a_only in range(n-both+1):
                for b_only in range(n-both-a_only+1):
                    a = frozenset(range(both+a_only))
                    b = frozenset(range(both)) | frozenset(range(both+a_only, both+a_only+b_only))
                    for m in range(n+1):
                        for k in range(n-m+1):
                            actual = pair_direct(n, a, b, m, k)
                            formula = pair_avoidance(n, len(a), len(b), len(b-a), m, k)
                            assert actual == formula, (n, a, b, m, k, actual, formula)
                            assert formula == pair_avoidance(n, len(b), len(a), len(a-b), k, m)
                            count += 1
                            if a <= b:
                                assert formula == nested_pair_avoidance(n, len(a), len(b), m, k)
                                nested += 1
    return count, nested


def check_iid():
    sample_checks = covariance_checks = 0
    cases = [
        ((F(1, 3), F(2, 3)), [({0}, 1), ({1}, 2)], 6),
        ((F(1, 5), F(1, 2), F(3, 10)), [({0}, 1), ({1}, F(3, 2)), ({2}, 2), ({0, 1}, F(1, 2))], 5),
        # Nonlaminar weighted coverage confirms no laminarity premise is hidden.
        ((F(1, 4), F(1, 4), F(1, 2)), [({0, 1}, F(2, 3)), ({1, 2}, F(3, 4)), ({0, 2}, 2)], 5),
    ]
    for probs, edges, max_n in cases:
        for n in range(1, max_n+1):
            records=[]
            for obs in product(range(len(probs)), repeat=n):
                w = prod(probs[z] for z in obs)
                means = [subset_mean(obs, edges, m) for m in range(n+1)]
                for m in range(n+1):
                    assert mean_pd(obs, edges, m) == means[m]
                    sample_checks += 1
                records.append((obs, w, means))
            assert sum(w for _,w,_ in records)==1
            for m in range(n+1):
                for k in range(n-m+1):
                    mu_m=sum(w*means[m] for _,w,means in records)
                    mu_k=sum(w*means[k] for _,w,means in records)
                    direct=sum(w*means[m]*means[k] for _,w,means in records)-mu_m*mu_k
                    estimated=sum(w*covariance_estimate(obs, edges, m, k) for obs,w,_ in records)
                    assert estimated == direct, (n,m,k,estimated,direct)
                    covariance_checks += 1
    return sample_checks, covariance_checks


def check_obstruction():
    # Directly interpolate the actual unconditional covariance on the positive
    # 2-tip tree; high finite differences certify degree m+k, exceeding n.
    from math import comb
    cases = 0
    tree = [({0},1),({1},2)]
    for n in range(1,6):
        obsmeans = [(obs,[subset_mean(obs,tree,m) for m in range(n+1)])
                    for obs in product(range(2),repeat=n)]
        for m in range(1,n+1):
            for k in range(1,n+1):
                if m+k <= n:
                    continue
                d=m+k
                values=[]
                for j in range(d+1):
                    q=F(j,d+1)
                    ws=[q**sum(obs)*(1-q)**(n-sum(obs)) for obs,_ in obsmeans]
                    e1=sum(w*vs[m] for w,(_,vs) in zip(ws,obsmeans))
                    e2=sum(w*vs[k] for w,(_,vs) in zip(ws,obsmeans))
                    e12=sum(w*vs[m]*vs[k] for w,(_,vs) in zip(ws,obsmeans))
                    values.append(e12-e1*e2)
                difference=sum((-1)**(d-j)*comb(d,j)*values[j] for j in range(d+1))
                assert difference != 0
                cases += 1
    return cases


if __name__=='__main__':
    pair,nested=check_pair_tables()
    sample,cov=check_iid()
    obstruction=check_obstruction()
    assert covariance_estimate((0,0,1,1),[({0},1),({1},2)],2) == F(-5,12)
    print(f'PASS: {pair} exact pair tables; {nested} nested shortcuts; '
          f'{sample} actual subset means; {cov} full iid covariance comparisons; '
          f'{obstruction} high-degree obstructions.')
