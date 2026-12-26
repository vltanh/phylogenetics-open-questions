"""Check exact posterior rewards and masked realignments by enumeration."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from solver import (best_path, posterior_rewards, robust_realign, same_structure_factor,
                    window_graph)

GAP = None


def enumerate_paths(graph, vertex=0):
    if vertex == len(graph) - 1:
        yield ()
    for edge in graph[vertex]:
        for suffix in enumerate_paths(graph, edge[0]):
            yield (edge,) + suffix


def literal_reference_distribution(graph):
    results, Z = [], F(0)
    for path in enumerate_paths(graph):
        for flags in product((0, 1), repeat=len(path)):
            prob = F(1)
            core = set()
            for (_, col, w0, w1), flag in zip(path, flags):
                prob *= w1 if flag else w0
                if flag:
                    core.add(col)
            Z += prob
            if prob:
                results.append((prob, core))
    return results, Z


def literal_score(candidate, references, Z, outside=0):
    result, candidate = F(0), set(candidate)
    for p, core in references:
        if outside + len(core):
            result += p * F(len(candidate & core), outside + len(core))
    return result / Z


def posterior_examples():
    rng = Random(2121)
    baseline = ((1, 1, 1), (2, GAP, 2))
    variants = ((), (0,), (2,), (0, 2), (0, 1, 2))
    n = 0
    for repeat in range(4):
        refs_graph = window_graph(baseline, (0, 1, 2), 3)
        weights = defaultdict(lambda: (F(rng.randrange(1, 4), 4), F(rng.randrange(4), 5)))
        weighted = [[(j, c, *weights[c]) for j, c in es] for es in refs_graph]
        ref, Z = literal_reference_distribution(weighted)
        for active in variants:
            graph = window_graph(baseline, active, 3)
            for outside in range(2):
                rewards = posterior_rewards(weighted, outside)
                actual, value = best_path(graph, rewards)
                candidates = [tuple(c for _, c in path) for path in enumerate_paths(graph)]
                for A in candidates:
                    assert sum(rewards.get(c, 0) for c in A) == literal_score(A, ref, Z, outside)
                assert value == max(literal_score(A, ref, Z, outside) for A in candidates)
                assert literal_score(actual, ref, Z, outside) >= literal_score(baseline, ref, Z, outside)
                lo = {c: v / 2 for c, v in rewards.items()}
                hi = {c: (v + 1) / 2 for c, v in rewards.items()}
                moved, guarantee = robust_realign(graph, baseline, lo, hi)
                base_set = set(baseline)
                brute = max(sum(lo.get(c, 0) for c in set(A) - base_set) -
                            sum(hi.get(c, 0) for c in base_set - set(A)) for A in candidates)
                assert guarantee == brute
                assert literal_score(moved, ref, Z, outside) - literal_score(baseline, ref, Z, outside) >= guarantee
                n += 1
    print(f"{n} masked expected-score and robust optimum cases checked against marked-path enumeration")


def from_hypotheses(hypotheses):
    """Build private path chains sharing endpoints, with hypothesis weight on first edge."""
    sink = 1 + sum(len(columns) - 1 for _, columns, _ in hypotheses)
    graph = [[] for _ in range(sink + 1)]
    next_vertex = 1
    for mass, columns, marked in hypotheses:
        u = 0
        for k, c in enumerate(columns):
            v = sink if k + 1 == len(columns) else next_vertex
            if v != sink:
                next_vertex += 1
            w = mass if k == 0 else F(1)
            graph[u].append((v, c, 0 if k in marked else w, w if k in marked else 0))
            u = v
    return graph


def rank_reversal():
    X, Y = (1, 1), (2, 1)
    a = (X, (2, 2), (3, 3))
    b = ((1, GAP), Y, (3, GAP), (GAP, 2), (GAP, 3))
    graph = from_hypotheses(((F(3, 5), a, {0, 1, 2}), (F(2, 5), b, {1})))
    raw = posterior_rewards(graph, normalized=False)
    norm = posterior_rewards(graph)
    assert raw[X] == F(3, 5) > raw[Y] == F(2, 5)
    assert norm[X] == F(1, 5) < norm[Y] == F(2, 5)
    c0 = (X, (2, GAP), (3, GAP), (GAP, 2), (GAP, 3))
    assert sum(raw.get(c, 0) for c in c0) > sum(raw.get(c, 0) for c in b)
    assert sum(norm.get(c, 0) for c in c0) < sum(norm.get(c, 0) for c in b)
    print("Posterior core membership ranks two legal candidates in the reverse order of expected CS")


def structure_example():
    start = ((1, 1, 1), (2, 2, GAP))
    corrected = ((1, 1, GAP), (2, 2, 1))
    predictions = {(0, 1): (0, 1), (1, 1): (0, 1),
                   (0, 2): (1, 0), (1, 2): (1, 0),
                   (2, 1): (F(9, 10), F(1, 10))}
    base = (F(1, 2), F(1, 2))
    w_old = same_structure_factor(start[0], predictions, base)
    w_new = same_structure_factor(corrected[1], predictions, base)
    graph = from_hypotheses(((w_old, start, {0}), (w_new, corrected, {1})))
    weights = posterior_rewards(graph, outside_cores=1)
    A, value = best_path(window_graph(start, (2,), 3), weights)
    assert A == corrected and value == F(9, 20)
    assert weights[start[0]] == F(1, 20) < value
    print("A single free row raises expected whole-CS by 0.4 under declared secondary-structure evidence")


def pair_core_disagreement():
    for n, m in ((3, 4), (5, 8), (12, 4)):
        reference = tuple((j,) * n for j in range(1, m + 1))
        shifted = tuple((j,) * (n - 1) + (j - 1 or GAP,) for j in range(1, m + 1))
        shifted += ((GAP,) * (n - 1) + (m,),)
        once = ((1,) * n,) + tuple(
            tuple(j if i == k else GAP for i in range(n))
            for k in range(n) for j in range(2, m + 1)
        )

        def pairs(cols):
            return {(i, j, c[i], c[j]) for c in cols for i, j in combinations(range(n), 2)
                    if c[i] is not GAP and c[j] is not GAP}

        r = pairs(reference)
        assert F(len(r & pairs(shifted)), len(r)) == F(n - 2, n) > F(1, m)
        assert F(len(r & pairs(once)), len(r)) == F(1, m)
        assert len(set(reference) & set(once)) == 1
        assert not set(reference) & set(shifted)
    print("Three SPS/whole-column disagreement cases checked")


if __name__ == "__main__":
    posterior_examples()
    rank_reversal()
    structure_example()
    pair_core_disagreement()
