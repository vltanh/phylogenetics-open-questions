"""Exact witnesses, global optimization comparisons, and reduction checks."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from anneal import compatible, exact_pair, greedy, landscape, marginals, signed_weights


def quadratic_chain(weights):
    best = {}
    for (i, j), w in sorted(weights.items()):
        prior = max((x for (a, b), x in best.items() if a < i and b < j), default=Q(0))
        best[i, j] = max(0, w + prior)
    return max(best.values(), default=0)


def check_chain():
    rng = Random(2007)
    for m, n in product(range(1, 9), repeat=2):
        weights = {(i, j): Q(rng.randrange(-8, 9), 3)
                   for i in range(1, m + 1) for j in range(1, n + 1)}
        score, chain = exact_pair(weights, n)
        assert score == quadratic_chain(weights)
        assert score == sum(weights[e] for e in chain)
        assert all(compatible(a, b) for a, b in combinations(chain, 2))
    print("64 randomized exact weighted-chain comparisons")


def check_landscapes():
    tested = 0
    for gamma, k, n in product((Q(0), Q(1, 5), Q(1), Q(8)), (1, 2, 4), (1, 3, 40)):
        length, posterior, guards, targets = landscape(gamma, k, n)
        gains = signed_weights(gamma, posterior)
        p, left, right = marginals(posterior)
        assert greedy(gamma, posterior) == greedy(gamma, posterior, ratio=True) == guards
        assert set(e for e, w in gains.items() if w > 0) == set(guards) | set(targets)
        if gamma:
            for i, j in product(range(1, length + 1), repeat=2):
                w = 2 * p.get((i, j), 0) - gamma * (2 - left.get(i, 0) - right.get(j, 0))
                if (i, j) not in guards and (i, j) not in targets:
                    assert w < 0
        assert all(not compatible(a, b) for a in guards for b in targets)
        g, t = sum(gains[e] for e in guards), sum(gains[e] for e in targets)
        assert exact_pair(gains, length)[0] == max(g, t)
        tested += 1
    print(f"{tested} exact coherent-posterior landscapes and both original priorities")


def partitions(n):
    if n == 0:
        yield ()
        return
    for groups in partitions(n - 1):
        yield groups + ((n,),)
        for i, group in enumerate(groups):
            yield groups[:i] + (group + (n,),) + groups[i + 1:]


def check_hardness_bridge():
    comparisons = 0
    for n in (2, 3, 4):
        pairs = tuple(combinations(range(1, n + 1), 2))
        for labels in product((0, 1), repeat=len(pairs)):
            for gamma in (Q(1, 4), Q(1), Q(9)):
                positives = [e for e, sign in zip(pairs, labels) if sign]
                p0 = gamma / (1 + gamma)
                epsilon = min(p0 / 2, (1 - p0) / (4 * (len(positives) + 1)))
                baseline = p0 - epsilon
                for partition in partitions(n):
                    same = {e for group in partition for e in combinations(group, 2)}
                    weight = sum(2 * ((1 + gamma) *
                                      (baseline + (2 * epsilon if e in positives else 0))
                                      - gamma) for e in same)
                    loss = sum((e in positives) != (e in same) for e in pairs)
                    assert weight == 2 * (1 + gamma) * epsilon * (len(positives) - loss)
                    assert baseline + 2 * epsilon * len(positives) < 1
                    comparisons += 1
    print(f"{comparisons} exact partition-score comparisons for the hardness reduction")


if __name__ == "__main__":
    check_chain()
    check_landscapes()
    check_hardness_bridge()
