from fractions import Fraction as F
from itertools import combinations, product
from math import log, prod
from random import Random

from barriers import active_path, depth_interval, threshold_certificate, widest


PATTERNS = (
    (0,0,0,0), (0,0,1,1), (0,1,0,1), (0,1,1,0),
    (1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1),
)
COUNTS = (59, 5, 11, 10, 7, 6, 2, 12)
RATES = ((1,35,10,2,4), (10,1,7,2,10))


def jc_probability(sibling, rates, site):
    p = tuple(F(value, 100) for value in rates)
    terms = []
    for a, b in product(range(4), repeat=2):
        leaf_terms = [
            (1-p[i] if site[i] == (a if i in (0,sibling) else b) else p[i]/3)
            for i in range(4)
        ]
        terms.append(prod(leaf_terms) * (1-p[4] if a == b else p[4]/3))
    return sum(terms) / 4


def quartet_fixture():
    scores = {
        (s, j): prod(jc_probability(s, rates, x)**n for x, n in zip(PATTERNS, COUNTS))
        for s in (1,2,3) for j, rates in enumerate(RATES)
    }
    projected = {s: max(scores[s,0], scores[s,1]) for s in (1,2,3)}
    start, goal = (2,0), (3,1)
    assert scores[goal] > scores[start] == projected[2]
    graph = {v: {u for u in scores if (u[0] == v[0]) != (u[1] == v[1])}
             for v in scores}
    topo = {s: set(projected) - {s} for s in projected}
    assert widest(topo, projected, 2, {3})[0] > scores[start]
    height, path = widest(graph, scores, start, {goal})
    assert height == scores[2,1] and height < scores[start]
    assert path == ((2,0), (2,1), (3,1))
    assert widest(graph, scores, (2,1), {goal})[0] > height
    ratio = scores[start]/height
    print(f"Exact quartet ratio > 1, added log-likelihood depth {log(float(ratio)):.9f}")


def threshold_checks():
    rng = Random(3792010)
    for _ in range(220):
        size = rng.randrange(3,7)
        graph = {i: set() for i in range(size)}
        for i, j in combinations(range(size), 2):
            if j - i == 1 or rng.choice((False, True)):
                graph[i].add(j)
                graph[j].add(i)
        start, goal = 0, size-1
        lower = {v:rng.randrange(-8,8) for v in graph}
        upper = {v:lower[v]+rng.randrange(1,6) for v in graph}
        cert = depth_interval(graph, lower, upper, start, {goal})
        all_depths = []
        for bits in product((0,1), repeat=size):
            scores = {v: (upper if bits[v] else lower)[v] for v in graph}
            h, path = widest(graph, scores, start, {goal})
            assert h == min(scores[v] for v in path[1:])
            reachable = [
                t for t in set(scores.values())
                if active_path(graph, {**scores, start: max(scores.values())}, start, {goal}, t)[0]
            ]
            assert h == max(reachable)
            all_depths.append(max(0, scores[start] - h))
            for q in range(-8,13):
                kind, witness = threshold_certificate(graph, lower, upper, start, {goal}, q)
                if kind == "path":
                    assert witness[0] == start and witness[-1] == goal
                    assert min(scores[v] for v in witness) >= q
                if kind == "cut":
                    assert goal not in witness
                    assert not active_path(graph, scores, start, {goal}, q)[0]
        assert cert == (min(all_depths), max(all_depths))
    print("220 small-graph interval and threshold certificates verified against all endpoint assignments")


if __name__ == "__main__":
    quartet_fixture()
    threshold_checks()
