"""Exercise the graph test, probability law and spectral determinant formula."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import isclose, log, prod
from pathlib import Path
import json
import random

import numpy as np
from scipy.linalg import expm
from structure import check, routes, search, weight
from verify_hazards import hazard_transform
import verify_graph
import verify_hazards


def integrate(data, cert, p, second, s):
    _, alpha, paths = routes(data)
    ages = data["ages"]
    root = max(ages.values()) * log(2)
    a = data["triple"][0]
    mass, value = F(0), 0.0
    for x, y in product(paths, repeat=2):
        prob = weight(x, y, p, alpha)
        mass += prob
        intervals = sorted((ages[v]*log(2), ages[u]*log(2),
                            1.0 if (u,v) == cert["edge"] else float(cert["remaining_rate"]))
                           for u,v in set(paths[x][a]) & set(paths[y][second]))
        value += float(prob) * hazard_transform(intervals, root, 1.0, s)
    assert mass == 1
    return value


def certificates(data, result):
    a, b, c = data["triple"]
    p = result["inheritance"]
    ab, ac = [integrate(data, result, p, x, 1.0) for x in (b,c)]
    assert ac - ab >= float(result["transform_gap_lower_bound"]) - 1e-14
    for h in p:
        def gap(q):
            pq = dict(p)
            pq[h] = q
            return integrate(data, result, pq, b, 1) - integrate(data, result, pq, c, 1)
        left, right, mid = gap(0), gap(1), gap(F(1,2))
        for q in [F(1,3),F(5,7)]:
            pred = (1-q)*left + q*right - (2*left + 2*right - 4*mid)*q*(1-q)
            assert isclose(pred, gap(q), abs_tol=2e-14)


def spectral():
    joint = np.zeros((4,4))
    columns, weights = [], []
    coal = [(0.3, 0.2), (0.7, 1.4)]
    for mix, pi in [(0.4, [0.1,0.2,0.3,0.4]), (0.6, [0.3,0.2,0.4,0.1])]:
        rates = np.array([[0,1,2,3],[1,0,2,1],[2,2,0,4],[3,1,4,0]], float)*pi
        rates -= np.diag(rates.sum(axis=1))
        for prob, t in coal:
            P = expm(t*rates)
            joint += mix*prob*P.T @ np.diag(pi) @ P
        D = np.diag(np.sqrt(pi))
        lam, U = np.linalg.eigh(D @ rates @ np.linalg.inv(D))
        columns.extend((np.sqrt(mix)*D @ U).T)
        weights.extend(sum(prob*np.exp(2*lam*t) for prob,t in coal))
    rhs = sum(np.linalg.det([columns[j] for j in subset])**2 *
              prod(weights[j] for j in subset) for subset in combinations(range(len(columns)),4))
    assert rhs > 0 and isclose(rhs, np.linalg.det(joint), rel_tol=1e-11)


def generated(rng, retics):
    """Insert directed arcs by subdividing two edges in a tree or network."""
    edges = [("r","v"),("v","a"),("v","b"),("r","c")]
    for i in range(retics):
        while True:
            (u,v),(x,y) = rng.sample(edges,2)
            anc = {u}
            for _ in edges:
                anc.update(a for a,b in edges if b in anc)
            if y not in anc:
                break
        l, h = "l"+str(i), "h"+str(i)
        edges = [e for e in edges if e not in {(u,v),(x,y)}]
        edges.extend([(u,l),(l,v),(x,h),(h,y),(l,h)])
    age = {x:0 for x in "abc"}
    for _ in edges:
        for u,v in edges:
            if v in age:
                age[u] = max(age.get(u,0), age[v]+1)
    return dict(ages=age,edges=edges,common={"h"+str(i):rng.choice([0,"1/2",1])
                                            for i in range(retics)})


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    verify_graph.main()
    verify_hazards.main()
    spectral()
    base = json.loads(Path(__file__).with_name("network.json").read_text())
    cert = check(base)
    assert cert["sharing_gap"] == F(1,8)
    assert cert["transform_gap_lower_bound"] == F(1,512)
    assert cert["remaining_rate"] == F(1,2048)
    large = dict(base, ages=dict(base["ages"],s=5,j=2),
                 edges=[e for e in base["edges"] if e != ["u","c"]] +
                 [["s","r"],["s","j"],["u","j"],["j","c"]])
    for h,j in product([0,"1/2",1],repeat=2):
        for data in [dict(base,common=dict(h=h)),dict(large,common=dict(h=h,j=j))]:
            result = check(data)
            assert result["status"] == search(data) == ("excluded" if h == 1 else "admitted")
            if h != 1:
                certificates(data,result)
    rng = random.Random(20261228)
    for r in range(5):
        for _ in range(15):
            data = generated(rng,r)
            for triple in permutations("abc"):
                instance = dict(data,triple=triple)
                assert search(instance) == check(instance)["status"]
    print("Route search, transform bounds, inheritance slices and reversible mixtures passed.")


if __name__ == "__main__":
    main()
