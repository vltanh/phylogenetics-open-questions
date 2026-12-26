#!/usr/bin/env python3
"""Finite checks independent of Lean; this does not establish the theorems."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from certify_mc import canonical, certify_histogram, laminar, nontrivial  # noqa: E402


def binary_split_systems(n):
    """Independent exhaustive enumeration as maximal compatible split sets."""
    universe = [m for m in range(0, 1 << n, 2) if nontrivial(m, n)]
    return [frozenset(S) for S in combinations(universe, n - 3) if laminar(S)]


def check_certificates():
    rng = random.Random(1999)
    accepted = total = 0
    tree_counts = {}
    for n, trials in ((4, 250), (5, 250), (6, 250), (7, 100)):
        trees = binary_split_systems(n)
        tree_counts[n] = len(trees)
        assert len(trees) == {4: 3, 5: 15, 6: 105, 7: 945}[n]
        universe = set().union(*trees)
        for test in range(trials):
            counts = {split: rng.randrange(8) for split in universe}
            if test % 2 == 0:
                true_tree = rng.choice(trees)
                counts = {split: rng.randrange(3, 8) if split in true_tree else rng.randrange(3)
                          for split in universe}
            result = certify_histogram(n, counts)
            total += 1
            if result is None:
                continue
            accepted += 1
            scores = [sum(counts[split] for split in tree) for tree in trees]
            maximum = max(scores)
            optimizers = [tree for tree, score in zip(trees, scores) if score == maximum]
            assert optimizers == [frozenset(result.splits)]
            assert result.minimum_selected_count > result.maximum_other_count
    return {"tree_counts": tree_counts, "histograms": total, "accepted": accepted}


def exact_iid_failure(p, good, bad, l):
    k = 3 * l
    failure = Fraction(0)
    for word in product(range(len(p)), repeat=k):
        counts = Counter(word)
        if all(counts[a] >= 3 for a in good) and all(counts[a] < 3 for a in bad):
            continue
        weight = Fraction(1)
        for a in word:
            weight *= p[a]
        failure += weight
    return failure


def check_probability():
    examples = [([Fraction(3, 4), Fraction(1, 8), Fraction(1, 8)], {0}, {1, 2}, 2),
                ([Fraction(3, 5), Fraction(1, 5), Fraction(1, 5)], {0}, {1, 2}, 3),
                ([Fraction(2, 3), Fraction(1, 6), Fraction(1, 6)], {0}, {1, 2}, 2)]
    results = []
    for p, good, bad, l in examples:
        x, y = min(p[a] for a in good), max(p[a] for a in bad)
        actual = exact_iid_failure(p, good, bad, l)
        bound = 3 * len(good) * (1 - x) ** l + comb(3 * l, 3) * y ** 2
        assert actual <= bound
        assert sum(p[a] ** 3 for a in bad) <= y ** 2
        results.append({"k": 3 * l, "failure": str(actual), "upper_bound": str(bound)})
    return results


def check_thresholds():
    p=(Fraction(4,5),Fraction(1,5),Fraction(0))
    q=(Fraction(2,3),Fraction(1,6),Fraction(1,6))
    for law in (p,q):
        for k in range(8):
            missed=Fraction(0)
            loss=Fraction(0)
            failures=[Fraction(0) for _ in range(k+2)]
            for word in product(range(3),repeat=k):
                c=Counter(word)
                weight=Fraction(1)
                for a in word:
                    weight*=law[a]
                if not c[0] or not c[1]:
                    missed+=weight
                if c[0]+c[2]<=c[1]+c[2]:
                    loss+=weight
                for r in range(len(failures)):
                    if c[0]<=r or max(c[1],c[2])>r:
                        failures[r]+=weight
            m=sum((1-law[a])**k for a in (0,1))
            assert m<=missed*(1+m)
            # The exclusive masses have ratio 4, hence the optimizer is 1/2.
            assert loss <= (1-law[0]/2+law[1])**k
            for r,value in enumerate(failures):
                for u in (Fraction(1,3),Fraction(1,2),Fraction(1)):
                    bound=(1-(1-u)*law[0])**k/u**r+comb(k,r+1)*law[1]**r
                    assert value<=bound
        # A zero-mass exclusive competitor can only tie by missing 0.
        if not law[2]:
            for k in range(8):
                ties=sum(law[1]**word.count(1) * law[0]**word.count(0)
                         for word in product(range(2),repeat=k) if word.count(0)<=word.count(2))
                assert ties==(1-law[0])**k
    return "passed"


def check_cfn_mass():
    """Enumerate every edge-flip set on a six-leaf caterpillar (512 sets)."""
    n = 6
    edges = [(0, 6), (1, 6), (6, 7), (2, 7), (7, 8), (3, 8), (8, 9), (4, 9), (5, 9)]
    p = [Fraction(i % 3 + 1, 200) for i in range(len(edges))]
    adjacency = {v: [] for v in range(10)}
    for i, (u, v) in enumerate(edges):
        adjacency[u].append((v, i)); adjacency[v].append((u, i))
    probs = Counter()
    for flip in product((0, 1), repeat=len(edges)):
        states = {0: 0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v, edge_id in adjacency[u]:
                if v not in states:
                    states[v] = states[u] ^ flip[edge_id]
                    stack.append(v)
        mask = canonical(sum(states[i] << i for i in range(n)), n)
        weight = Fraction(1)
        for value, mutation in zip(flip, p):
            weight *= mutation if value else 1 - mutation
        probs[mask] += weight
    true = frozenset({canonical(3, n), canonical(7, n), canonical(15, n)})
    assert true in binary_split_systems(n)
    mu = min(p[i] for i, (u, v) in enumerate(edges) if u >= n and v >= n)
    u = max(p)
    assert mu >= 12 * u ** 2
    no_change = Fraction(1)
    for mutation in p:
        no_change *= 1 - mutation
    x = mu * no_change
    y = 2 * (mu + u) ** 2 * (1 + mu + u)
    assert all(probs[s] >= x for s in true)
    false = [s for s in probs if nontrivial(s, n) and s not in true]
    assert all(probs[s] <= y for s in false)
    return {"n": n, "edge_flip_sets": 2 ** len(edges),
            "min_true_mass": str(min(probs[s] for s in true)),
            "max_false_mass": str(max(probs[s] for s in false)),
            "true_lower_bound": str(x), "false_upper_bound": str(y)}


if __name__ == "__main__":
    import json
    report = {"variable_threshold_and_scores":check_thresholds(), "certificate": check_certificates(),
              "exact_probability": check_probability(), "cfn_mass": check_cfn_mass()}
    print(json.dumps(report, indent=2))
