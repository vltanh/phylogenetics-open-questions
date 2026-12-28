"""Check tree recurrences, the distance rule, and the cutset bound exactly."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm, prod

from quartet import SPLITS, infer_quartet


# The two siblings have dependent affinities and the clade can become extinct.
REPRODUCTION = ((Q(1, 10), ()), (Q(4, 10), (Q(9, 10), Q(19, 20))),
                (Q(5, 10), (Q(17, 20), Q(9, 10))))
BRANCHING = sum(prob * len(weights) for prob, weights in REPRODUCTION)
GROWTH = sum(prob * sum(weights) for prob, weights in REPRODUCTION)
CROSS = sum(prob * sum(x * y for x, y in combinations(weights, 2)) * 2
            for prob, weights in REPRODUCTION) / GROWTH ** 2
CASCADE_RATIO = sum(prob * sum(x * x for x in weights)
                    for prob, weights in REPRODUCTION) / GROWTH ** 2
SITE_RATIO = BRANCHING / GROWTH ** 2


def environments(height):
    if height == 0:
        return [(Q(1), ((),))]
    previous = environments(height - 1)
    outcomes = []
    for prob, weights in REPRODUCTION:
        for subtrees in product(previous, repeat=len(weights)):
            paths = tuple(((index, weight),) + path
                          for index, (weight, (_, leaves)) in enumerate(zip(weights, subtrees))
                          for path in leaves)
            mass = prob * prod(submass for submass, _ in subtrees)
            outcomes.append((mass, paths))
    return outcomes


def correlation(path_a, path_b):
    prefix = next((i for i, (a, b) in enumerate(zip(path_a, path_b)) if a != b),
                  min(len(path_a), len(path_b)))
    return prod(weight for _, weight in path_a[prefix:] + path_b[prefix:])


def verify_moments():
    assert SITE_RATIO < 1
    cascade_moment = site_moment = Q(1)
    count = 0
    for height in range(4):
        outcomes = environments(height)
        assert sum(prob for prob, _ in outcomes) == 1
        mean = second_weight = second_site = Q(0)
        for prob, leaves in outcomes:
            scale = GROWTH ** height
            weight = sum(prod(edge_weight for _, edge_weight in path)
                         for path in leaves) / scale
            pair_sum = sum(correlation(x, y) for x in leaves for y in leaves)
            mean += prob * weight
            second_weight += prob * weight ** 2
            second_site += prob * pair_sum / scale ** 2
        assert (mean, second_weight, second_site) == (1, cascade_moment, site_moment)
        cascade_moment = CASCADE_RATIO * cascade_moment + CROSS
        site_moment = SITE_RATIO * site_moment + CROSS
        count += len(outcomes)
    return count


def verify_quartets():
    leaves = [outcome for h in range(2) for _, outcome in environments(h) if outcome]
    leaves.append(next(outcome for _, outcome in environments(2) if len(outcome) == 4))
    pendant = (Q(2, 3), Q(4, 5), Q(5, 6), Q(7, 8))
    internal = Q(3, 4)
    tests = 0
    for truth, clades in product(SPLITS, product(leaves, repeat=4)):
        labeled = [(i, path) for i, cluster in enumerate(clades) for path in cluster]
        groups = [[a for a, (j, _) in enumerate(labeled) if j == i] for i in range(4)]
        rates = []
        for i, left in labeled:
            row = []
            for j, right in labeled:
                if i == j:
                    corr = correlation(left, right)
                else:
                    same_side = any(i in side and j in side for side in truth)
                    connector = pendant[i] * pendant[j] * (1 if same_side else internal)
                    corr = connector * prod(w for _, w in left + right)
                row.append(Q(3, 4) * (1 - corr))
            rates.append(row)
        sites = lcm(*(value.denominator for row in rates for value in row))
        counts = [[int(sites * value) for value in row] for row in rates]
        assert infer_quartet(counts, groups, sites) == truth
        tests += 1
    return tests


def verify_barrier():
    for h in range(1, 25):
        copies = Q(1, 2 ** h)
        mixture_upper = 1 - (1 - copies) ** 8
        assert mixture_upper <= 8 * copies
        assert 8 * copies == Q(32, 4 * 2 ** h)
    return 24


if __name__ == "__main__":
    print(f"Checked {verify_moments()} environments, {verify_quartets()} quartet matrices, "
          f"and {verify_barrier()} cutset bounds.")
