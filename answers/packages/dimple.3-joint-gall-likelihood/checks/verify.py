"""Compare the subset DP with exhaustive displayed-tree graph scoring."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations
import json
from math import exp, log, prod
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from joint_gall import candidate_solver


def rooted_graph(h, left, right):
    root, hybrid = ("root",), ("hybrid",)
    parents = {("tip", h): [hybrid]}
    for arm in (left, right):
        previous = root
        for t in arm:
            parents["branch", t] = [previous]
            parents["tip", t] = [("branch", t)]
            previous = ("branch", t)
        parents.setdefault(hybrid, []).append(previous)
    return root, hybrid, parents


def displayed_parents(graph, side):
    root, hybrid, parents = graph
    return {v: new_parent[side if v == hybrid else 0] for v, new_parent in parents.items()}


def triple_tree(parents, triple, length):
    def ancestor_route(tip):
        previous = ("tip", tip)
        route = {previous: 0.0}
        while previous in parents:
            nxt = parents[previous]
            route[nxt] = route[previous] + length.get((previous, nxt), 1.0)
            previous = nxt
        return route

    routes = {t: ancestor_route(t) for t in triple}
    deepest = {}
    for s, t in combinations(triple, 2):
        shared = set(routes[s]) & set(routes[t])
        deepest[s, t] = min(shared, key=routes[s].__getitem__)
    for (s, t), ancestor in deepest.items():
        u = next(v for v in triple if v not in (s, t))
        if ancestor not in routes[u]:
            common = min(set(routes[s]) & set(routes[u]), key=routes[s].__getitem__)
            return u, routes[s][common] - routes[s][ancestor]
    raise AssertionError("displayed tree must be resolved")


def graph_score(triples, outgroups, counts, smoothing, gamma, tail=F(0)):
    def probability(o0, o1, observed):
        r = gamma*(o0 == observed) + (1-gamma)*(o1 == observed)
        return smoothing/3+(1-smoothing)*(r+tail*(1-r)/3)
    return prod(probability(o0,o1,observed)**n
                for triple,o0,o1 in zip(triples,*outgroups)
                for observed,n in counts.get(triple,{}).items())


def exhaustive(taxa, counts, smoothing, grid, constraints=None, hybrids=None, required_tree=None, stats=None, tail=F(0)):
    triples = list(combinations(taxa, 3))
    counts = {slot: counts.get(slot, {}) for slot in triples}
    constraints = {} if constraints is None else constraints
    best = None
    for h in (taxa if hybrids is None else hybrids):
        rest = [x for x in taxa if x != h]
        for order in permutations(rest):
            for k in range(len(rest)+1):
                left, right = order[:k], order[k:]
                rooted = rooted_graph(h, left, right)
                trees = [displayed_parents(rooted, i) for i in range(2)]
                outgroups = [tuple(triple_tree(tr, t, {})[0] for t in triples) for tr in trees]
                if required_tree is not None and required_tree not in outgroups:
                    continue
                for i, triple in enumerate(triples):
                    if triple not in constraints:
                        continue
                    if h not in triple:
                        signature = ("tree", outgroups[0][i])
                    else:
                        arms = frozenset(tuple(x for x in arm if x in triple) for arm in (left, right))
                        signature = ("gall", h, arms)
                    if signature != constraints[triple]:
                        break
                else:
                    for gamma in grid:
                        probability = graph_score(triples, outgroups, counts, smoothing, gamma, tail)
                        if stats is not None:
                            stats["exhaustive_network_scores"] += 1
                        if best is None or probability > best[0]:
                            best = probability, h, left, right, gamma
    return best


def check_dynamic_program(stats):
    rng = random.Random(80461)
    for n in range(3, 7):
        taxa = tuple(range(n))
        triples = tuple(combinations(taxa, 3))
        for rep in range(7 if n < 6 else 3):
            counts = {t: {x: rng.randrange(4) for x in t} for t in triples}
            eps = F(rng.randrange(1, 5), 6)
            grid = (F(1,3), F(1,2), F(3,4))
            constraint = {}
            if rep % 3 == 1:
                a, b, h = triples[0]
                constraint[triples[0]] = ("gall", h, frozenset(((a,), (b,))))
            if rep % 3 == 2:
                constraint[triples[0]] = ("tree", -1)
            allowed = taxa if rep % 2 else taxa[:2]
            exact = candidate_solver(taxa, counts, eps, grid, constraint, allowed)
            brute = exhaustive(taxa, counts, eps, grid, constraint, allowed, stats=stats)
            assert (exact is None) == (brute is None)
            if exact is not None:
                assert exact[0] == brute[0]
                score, h, left, right, gamma = exact
                rooted = rooted_graph(h, left, right)
                trees = [displayed_parents(rooted, i) for i in range(2)]
                outgroups = [tuple(triple_tree(tr, t, {})[0] for t in triples) for tr in trees]
                assert graph_score(triples, outgroups, counts, eps, gamma) == score
                assert set((h, *left, *right)) == set(taxa)
            stats["profile_optimizations"] += 1


@cache
def binary_trees(taxa):
    if len(taxa) == 1:
        return (taxa[0],)
    result = []
    for k in range(1, len(taxa)):
        for rest in combinations(taxa[1:], k-1):
            left = (taxa[0], *rest)
            right = tuple(x for x in taxa if x not in left)
            result.extend((a,b) for a in binary_trees(left) for b in binary_trees(right))
    return tuple(result)


def tree_edges(tree):
    parents = {}
    def walk(vertex, parent):
        if isinstance(vertex, tuple):
            node = ("inner", vertex)
            walk(vertex[0], node)
            walk(vertex[1], node)
        else:
            node = ("tip", vertex)
        if parent is not None:
            parents[node] = parent
    walk(tree, None)
    return parents


def backbone_obstruction(stats):
    taxa = (0, 1, 2, 3)
    triples = tuple(combinations(taxa, 3))
    tree_patterns = {tuple(triple_tree(tree_edges(tree), t, {})[0] for t in triples)
                     for tree in binary_trees(taxa)}
    counts = dict(zip(triples, ({0:3,1:2,2:1}, {0:4,1:2,3:1},
                                {0:1,2:5,3:3}, {1:4,2:5,3:1})))
    eps, gamma = F(1,10), F(1,2)
    tree_scores = {pattern: sum(counts[t][p] for t,p in zip(triples, pattern))
                   for pattern in tree_patterns}
    maximum = max(tree_scores.values())
    assert [p for p,v in tree_scores.items() if v == maximum] == [(2,0,2,2)]
    assert sorted(tree_scores.values()) == [6,7,7,8,9,9,11,11,12,12,13,13,13,14,15]
    by_hybrid = []
    for h in taxa:
        row = []
        for required in (None,(2,0,2,2)):
            win = exhaustive(taxa, counts, eps, (gamma,), hybrids=[h], required_tree=required)
            if win is None:
                row.append(None)
                continue
            graph = rooted_graph(*win[1:4])
            bins = [0,0,0]
            for triple in triples:
                pair = [triple_tree(displayed_parents(graph,i),triple,{})[0] for i in (0,1)]
                for observed, count in counts[triple].items():
                    bins[pair.count(observed)] += count
            row.append(tuple(bins))
        by_hybrid.append(row)
    assert by_hybrid == [[(10,17,5),None],[(9,18,5),(9,18,5)],
                         [(9,19,4),(9,19,4)],[(7,23,2),(11,20,1)]]
    exact = candidate_solver(taxa, counts, eps, (gamma,))
    assert exact[0] == exhaustive(taxa, counts, eps, (gamma,))[0]
    restricted = exhaustive(taxa, counts, eps, (gamma,), required_tree=(2,0,2,2))
    assert exact[0] / restricted[0] == F(20511149, 702464)
    stats["fixed_backbone_obstructions"] += 1
    stats["fixed_backbone_likelihood_ratio"] = str(exact[0] / restricted[0])


def check_finite_bound(stats):
    rng = random.Random(2312015)
    for n in range(3, 8):
        for case in range(30):
            taxa = list(range(n))
            rng.shuffle(taxa)
            h, rest = taxa[0], taxa[1:]
            k = rng.randrange(n)
            graph = rooted_graph(h, rest[:k], rest[k:])
            length_lower = rng.uniform(0.2, 8)
            lengths = {(v,p): length_lower + rng.random() for v, ps in graph[2].items() for p in ps}
            eps = rng.uniform(0.1, 1)
            gamma = rng.random()
            for triple in combinations(taxa, 3):
                out0, len0 = triple_tree(displayed_parents(graph, 0), triple, lengths)
                out1, len1 = triple_tree(displayed_parents(graph, 1), triple, lengths)
                assert min(len0, len1) >= length_lower - 1e-10
                for x in triple:
                    finite = lambda out, t: (1 if out == x else 0) + (
                        1/3 - int(out == x)) * exp(-t)
                    a = eps/3 + (1-eps)*(gamma*finite(out0, len0) + (1-gamma)*finite(out1, len1))
                    b = eps/3 + (1-eps)*(gamma*int(x == out0) + (1-gamma)*int(x == out1))
                    d = (1-eps)/eps*exp(-length_lower)
                    assert -2*d - 1e-12 <= log(a)-log(b) <= d + 1e-12
                    raw = (a-eps/3)/(1-eps)
                    saturated = (b-eps/3)/(1-eps)
                    assert raw <= saturated + (1-saturated)*exp(-length_lower)/3 + 1e-12
                    stats["finite_log_bounds"] += 1
                    stats["finite_upper_factors"] += 1
    taxa = (0,1,2,3,4)
    triples = tuple(combinations(taxa, 3))
    counts = {t: {x:rng.randrange(5) for x in t} for t in triples}
    grid = (F(1,4),F(1,2),F(3,4))
    tail = F(3,8)
    upper = candidate_solver(taxa, counts, F(0), grid, upper_tail=tail)
    brute = exhaustive(taxa, counts, F(0), grid, tail=tail, stats=stats)
    assert upper[0] == brute[0]
    stats["finite_upper_optimizations"] += 1


if __name__ == "__main__":
    stats = Counter()
    check_dynamic_program(stats)
    backbone_obstruction(stats)
    check_finite_bound(stats)
    print(json.dumps(dict(stats), indent=2, sort_keys=True))
