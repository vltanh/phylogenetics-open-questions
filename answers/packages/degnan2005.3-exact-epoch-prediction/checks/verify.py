"""Dependency-free exact reference computations for the shared-epoch model."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb


@cache
def topologies(bits):
    if bits & (bits - 1) == 0:
        return (bits,)
    first = bits & -bits
    out = []
    subset = (bits - 1) & bits
    while subset:
        if subset & first:
            out.extend(product(topologies(subset), topologies(bits ^ subset)))
        subset = (subset - 1) & bits
    return tuple(out)


def targets(tree, merges):
    if isinstance(tree, int):
        return tree
    first, second = (targets(child, merges) for child in tree)
    parent = first | second
    merges[tuple(sorted((first, second)))] = parent
    return parent


def epoch(distribution, populations, pair_rate, required, cutoff):
    """Triangular scan. cutoff=None denotes the ancestral root population."""
    work = defaultdict(lambda: defaultdict(F))
    outgoing = defaultdict(F)
    size = max((sum(map(len, state)) for state in distribution), default=0)
    for state, mass in distribution.items():
        work[sum(map(len, state))][state] += mass
    for grade in range(size, -1, -1):
        for state, mass in work[grade].items():
            total = F(0)
            allowed = []
            for locus, forest in enumerate(state):
                ownership = {
                    lineage: next(p for p in populations if lineage & p == lineage)
                    for lineage in forest
                }
                for left, right in combinations(forest, 2):
                    if ownership[left] != ownership[right]:
                        continue
                    rate = pair_rate[locus][ownership[left]]
                    total += rate
                    parent = required[locus].get((left, right))
                    if parent is not None:
                        merged = tuple(sorted((set(forest) - {left, right}) | {parent}))
                        successor = state[:locus] + (merged,) + state[locus + 1 :]
                        allowed.append((successor, rate))
            if cutoff is not None:
                outgoing[state] += mass * cutoff / (cutoff + total)
                divisor = cutoff + total
            elif total == 0:
                assert grade == len(state)
                outgoing[state] += mass
                continue
            else:
                divisor = total
            for successor, rate in allowed:
                work[grade - 1][successor] += mass * rate / divisor
    return outgoing


def likelihood(n, ranked, clocks, genes, locus_rates=None):
    leaves = tuple(1 << i for i in range(n))
    locus_rates = [F(1)] * len(genes) if locus_rates is None else locus_rates
    assert len(locus_rates) == len(genes) and all(rate > 0 for rate in locus_rates)
    required = []
    for tree in genes:
        merges = {}
        assert targets(tree, merges) == (1 << n) - 1
        required.append(merges)
    state = (leaves,) * len(genes)
    mass = {state: F(1)}
    pops = leaves
    for (left, right), clock in zip(ranked, clocks, strict=True):
        rates = [{p: rate for p in pops} for rate in locus_rates]
        mass = epoch(mass, pops, rates, required, clock)
        pops = tuple(sorted((set(pops) - {left, right}) | {left | right}))
    assert len(pops) == 1
    rates = [{pops[0]: rate} for rate in locus_rates]
    root = epoch(mass, pops, rates, required, None)
    return root[(pops,) * len(genes)]


def histories(populations):
    if len(populations) == 1:
        yield ()
        return
    for left, right in combinations(populations, 2):
        next_populations = tuple(sorted((set(populations) - {left, right}) | {left | right}))
        for remainder in histories(next_populations):
            yield ((left, right),) + remainder


def check_gene_likelihoods():
    gene_trees = tuple(topologies(7))
    ranked = ((1, 2), (3, 4))
    clocks = (F(4), F(1))
    matching = ((1, 2), 4)
    assert likelihood(3, ranked, clocks, ()) == 1
    assert likelihood(3, ranked, clocks, (matching,)) == F(2, 3)
    assert likelihood(3, ranked, clocks, (matching, matching)) == F(13, 27)
    every_pair = [likelihood(3, ranked, clocks, pair) for pair in product(gene_trees, repeat=2)]
    assert sum(every_pair) == 1
    assert 1 - sum(likelihood(3, ranked, clocks, (g, g)) for g in gene_trees) == F(4, 9)
    ranked_priors = tuple(histories((1, 2, 4)))
    weights = [likelihood(3, h, clocks, (matching,)) / 3 for h in ranked_priors]
    evidence = sum(weights)
    assert evidence == F(1, 3)
    assert sorted(weight / evidence for weight in weights) == [F(1, 6), F(1, 6), F(2, 3)]
    future = sum(likelihood(3, h, clocks, (matching, matching)) / 3 for h in ranked_priors) / evidence
    assert future == F(5, 9)

    other_g = next(g for g in gene_trees if g != matching)
    disagree_both = likelihood(3, ranked, clocks, (other_g, other_g), [F(2), F(3)])
    assert disagree_both == F(1, 9) * F(1, 1 + 2 + 3)

    four = tuple(topologies(15))
    assert len(four) == 15
    rank4 = ((1, 2), (4, 8), (3, 12))
    clock4 = (F(5), F(9, 4), F(7, 4))
    for g in four:
        joint = sum(likelihood(4, rank4, clock4, (g, h)) for h in four)
        assert joint == likelihood(4, rank4, clock4, (g,))
    assert sum(likelihood(4, rank4, clock4, (g,)) for g in four) == 1
    print("Exact joint race, killed mass, unequal locus rates, posterior and predictive checks passed.")


def moment(n, clocks, coal, a):
    """O(n) projection for one marked triple."""
    mass = {3: F(1)}
    for k in range(n, 1, -1):
        following = defaultdict(F)
        for z, weight in mass.items():
            if z == 2:
                weight *= clocks[k] / (clocks[k] + a * coal[k])
            p = F(comb(z, 2), comb(k, 2))
            if p:
                following[z - 1] += p * weight
            if p != 1:
                following[z] += (1 - p) * weight
        mass = following
    assert set(mass) == {1}
    return mass[1]


def history_moment(n, history, clocks, coal, a):
    populations = tuple(1 << i for i in range(n))
    weight = F(1)
    for (left, right), k in zip(history, range(n, 1, -1), strict=True):
        if sum(bool(pop & 7) for pop in populations) == 2:
            weight *= clocks[k] / (clocks[k] + a * coal[k])
        populations = tuple(sorted((set(populations) - {left, right}) | {left | right}))
    return weight


def check_triplets():
    count = 0
    for n in range(3, 7):
        clocks = {k: F(2 * k, 3) for k in range(2, n + 1)}
        coal = {k: F(1, k) for k in range(2, n + 1)}
        ranked = tuple(histories(tuple(1 << i for i in range(n))))
        for a in (1, 2):
            exhaustive = sum(history_moment(n, h, clocks, coal, a) for h in ranked) / len(ranked)
            assert exhaustive == moment(n, clocks, coal, a)
            count += len(ranked)
    rates3 = {2: F(1), 3: F(1)}
    m1, m2 = (moment(3, rates3, rates3, a) for a in (1, 2))
    assert (m1, m2) == (F(1, 2), F(1, 3))
    assert F(4, 3) * m1 - F(2, 3) * m2 == F(4, 9)
    print(f"Triplet recursion agrees with {count} exact ranked-history sums.")


if __name__ == "__main__":
    check_gene_likelihoods()
    check_triplets()
