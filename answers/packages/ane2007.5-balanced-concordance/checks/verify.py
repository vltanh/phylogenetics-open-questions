"""Exact checks against complete assignments and the 100-gene conditional law."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod

from occupancies import (
    agreeing_pairs, block_key, block_weight, calibration, conditional_weights,
)


def tail_sums(counter):
    total = sum(counter.values())
    return [sum(v for d, v in counter.items() if d >= threshold) / total
            for threshold in sorted(counter)]


def check_small_joint():
    a, gamma = Q(1, 4), Q(2, 3)
    n, topologies = 6, 3
    labels = range(topologies)
    scores = {0: Q(3, 4), 1: Q(1, 8), 2: Q(5, 12)}
    for keep_largest in (False, True):
        ratios = calibration(n, topologies, a, gamma, keep_largest)
        by_stratum = defaultdict(lambda: [Q(0), Q(0)])
        dispersion = defaultdict(lambda: (defaultdict(Q), defaultdict(Q)))
        exact = {}
        for z in product(labels, repeat=n):
            sizes = [z.count(t) for t in labels if t in z]
            key = block_key(sizes, keep_largest)
            original = prod(block_weight(a, Q(1), s) for s in sizes)
            balanced = prod(block_weight(a, gamma, s) for s in sizes) * ratios[key]
            d = sum(map(agreeing_pairs, sizes))
            by_stratum[key][0] += original
            by_stratum[key][1] += balanced
            dispersion[key][0][d] += original
            dispersion[key][1][d] += balanced
            exact[z] = balanced
        assert all(base == tilt for base, tilt in by_stratum.values())
        for base, tilt in dispersion.values():
            assert all(b >= t for b,t in zip(tail_sums(base), tail_sums(tilt), strict=True))
        for rest in product(labels, repeat=n-1):
            conditional = conditional_weights(rest, scores, a, gamma, ratios, keep_largest)
            truth = {t: scores[t] * exact[rest+(t,)] for t in labels}
            assert all(conditional[t]/sum(conditional.values()) == truth[t]/sum(truth.values())
                       for t in labels)


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for size in range(1, n-k+2):
            for rest in compositions(n-size, k-1):
                yield (size,) + rest


def profile_summary(n, k, gamma, keep_largest=False):
    """Use the limit a->0 of each block coefficient, proportional to 1/size."""
    strata = defaultdict(list)
    powers = [gamma**d for d in range(agreeing_pairs(n)+1)]
    for sizes in compositions(n,k):
        ordered = tuple(sorted(sizes, reverse=True))
        d = sum(map(agreeing_pairs, sizes))
        strata[ordered[0] if keep_largest else 0].append((ordered, Q(1, prod(sizes)), powers[d]))
    total = Q(0)
    means = [Q(0)] * k
    for rows in strata.values():
        original_mass = sum(w for _,w,_ in rows)
        shifted_mass = sum(w*r for _,w,r in rows)
        for j in range(k):
            means[j] += sum(ordered[j] * w*r for ordered,w,r in rows) * original_mass/shifted_mass
        total += original_mass
    return tuple(x/total for x in means)


def validate_source_example():
    base2 = profile_summary(100, 2, Q(1))
    base3 = profile_summary(100, 3, Q(1))
    changed2 = profile_summary(100, 2, Q(19,20))
    changed3 = profile_summary(100, 3, Q(19,20), True)
    assert tuple(round(float(x),1) for x in base2) == (86.7,13.3)
    assert all(abs(value-target) < Q(7,100) for value,target in zip(base3,(Q(765,10),Q(188,10),Q(47,10)),strict=True))
    assert changed2[0] < base2[0]
    assert changed3[0] == base3[0] and changed3[1]-changed3[2] < base3[1]-base3[2]
    for name,row in (("K=2 baseline",base2),("K=2 tilted",changed2),
                     ("K=3 baseline",base3),("K=3 tilted, same largest count law",changed3)):
        print(name, " ".join(f"{float(v):.4f}" for v in row))



def check_size_consistent_option():
    beta, a = Q(2), Q(1, 4)
    labels = set(range(3))
    available = [(set(chosen), Q(1, 2*comb(3,c))) for c in (2,3) for chosen in combinations(labels,c)]

    def integrate(z):
        used = set(z)
        common = prod(block_weight(beta, Q(1), z.count(t)) for t in used)
        return common * sum(w / block_weight(beta*len(chosen), Q(1), len(z))
                            for chosen,w in available if used <= chosen)

    for n in range(1,6):
        for z in product(range(3), repeat=n):
            assert integrate(z) == sum(integrate(z+(x,)) for x in labels)
    for u in range(1,8):
        for v in range(u+2,10):
            ratio = lambda m: block_weight(beta,Q(1),m) / block_weight(a,Q(1),m)
            assert ratio(u)*ratio(v) < ratio(u+1)*ratio(v-1)


if __name__ == "__main__":
    check_small_joint()
    validate_source_example()
    check_size_consistent_option()
    print("Exact stratum masses, imbalance tails, collapsed conditionals and mixture consistency verified.")
