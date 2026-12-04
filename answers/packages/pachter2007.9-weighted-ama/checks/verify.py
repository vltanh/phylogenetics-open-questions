"""Exhaustive small weighted AMA metric and Bayes decoder checks."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from weighted_ama import decode, distance, features, is_metric, margin, matchings


def expected_distance(a, posterior, left, right, weights):
    return sum(p*distance(a,b,left,right,weights) for b,p in posterior.items())


def marginals(posterior,n,m):
    return tuple(tuple(sum(p for a,p in posterior.items() if (i,j) in a)
                       for j in range(m)) for i in range(n))


def all_pairs(candidate):
    return tuple(combinations(candidate,2))


def exhaustive_metrics():
    cases = 0
    for n,m in ((1,1),(1,2),(2,1),(2,2)):
        states = list(matchings(n,m))
        for row in product((-1,0,1),repeat=n+m+n*m):
            left,right = row[:n],row[n:n+m]
            w = tuple(row[n+m+i*m:n+m+(i+1)*m] for i in range(n))
            matrix = [[distance(a,b,left,right,w) for b in states] for a in states]
            true_metric = (
                all(matrix[i][j] > 0 for i,j in combinations(range(len(states)),2))
                and all(matrix[i][k] <= matrix[i][j]+matrix[j][k]
                        for i,j,k in product(range(len(states)),repeat=3)))
            assert true_metric == is_metric(left,right,w), (left,right,w)
            cases += 1
    print(f'{cases} exhaustive signed tariff classifications.')


def margin_checks():
    rng = Random(18429)
    cases = 0
    for n,m in ((1,1),(1,4),(4,1),(2,3),(3,2),(3,3),(3,4),(4,4)):
        states = list(matchings(n,m))
        assert len(states)==comb(n+m,n)
        for _ in range(32):
            left = tuple(F(rng.randrange(4),3) for _ in range(n))
            right = tuple(F(rng.randrange(4),3) for _ in range(m))
            w = tuple(tuple(F(rng.randrange(5),2) for _ in range(m)) for _ in range(n))
            true_margin = min(distance(a,b,left,right,w) for a,b in all_pairs(states))
            got,path = margin(left,right,w)
            a,b = frozenset(path[::2]),frozenset(path[1::2])
            assert a in states and b in states and a != b
            assert got == true_margin == distance(a,b,left,right,w)
            cases += 1
    for n in range(2,15):
        path = tuple((i,j) for i in range(n) for j in range(n) if i-j in (0,1))
        left = (0,*([1]*(n-1)))
        right = (*([1]*(n-1)),0)
        w = tuple(tuple(int((i,j) not in path) for j in range(n)) for i in range(n))
        got,certificate=margin(left,right,w)
        assert got==0 and len(certificate)==2*n-1
        assert all(distance(frozenset(),{(i,j)},left,right,w)>0
                   for i,j in product(range(n), repeat=2))
    print(f'{cases} exhaustive margin checks and 13 long zero-distance witnesses.')


def risk_checks():
    rng = Random(72219)
    cases = 0
    for n,m in ((1,1),(2,1),(1,3),(2,2),(3,3),(4,4)):
        states = list(matchings(n,m))
        for _ in range(40):
            mass = dict(zip(states,(rng.randrange(1,10) for _ in states)))
            posterior = {a:F(p,sum(mass.values())) for a,p in mass.items()}
            left = tuple(rng.randrange(5) for _ in range(n))
            right = tuple(rng.randrange(5) for _ in range(m))
            match = tuple(tuple(rng.randrange(6) for _ in range(m)) for _ in range(n))
            probabilities = marginals(posterior,n,m)
            candidate = decode(left,right,match,probabilities)
            assert expected_distance(candidate,posterior,left,right,match) == min(
                expected_distance(a,posterior,left,right,match) for a in states)
            additive = tuple(tuple(x+y for y in right) for x in left)
            got,_ = margin(left,right,additive)
            assert got == min(left)+min(right)
            for a in states:
                ma,ga,ha=features(a,n,m)
                assert sum(additive[i][j] for i,j in ma)+sum(left[i] for i in ga)+sum(right[j] for j in ha)==sum(left)+sum(right)
            cases += 1
    print(f'{cases} exact risk decoders and endpoint-additive separation checks.')


def class_flip():
    states = tuple(matchings(2,2))
    masses = (1,1,1,4,2,4)
    posterior = {a:F(p,sum(masses)) for a,p in zip(states,masses)}
    for left,right,winner,rival,winning_risk,rival_risk in (
            ((1,1),(1,1),4,5,F(29,13),F(30,13)),
            ((1,4),(4,1),5,4,F(75,13),F(77,13))):
        weights = tuple(tuple(a+b for b in right) for a in left)
        assert is_metric(left,right,weights)
        risks = [expected_distance(a,posterior,left,right,weights) for a in states]
        assert risks[winner] == winning_risk and min(risks) == winning_risk
        assert risks.count(winning_risk) == 1 and risks[rival] == rival_risk
    print('Positive class-weight shift flips the unique Bayes optimum, with both risks checked.')


if __name__=='__main__':
    exhaustive_metrics()
    margin_checks()
    risk_checks()
    class_flip()
