"""Check exact partition and Markov identities on finite abstract inputs."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import prod

from verify import fast_normalizers


def partitions(mask):
    """Enumerate canonical restricted-growth label sequences."""
    items = [1 << a for a in range(mask.bit_length()) if mask & (1 << a)]

    def grow(position, groups):
        if position == len(items):
            yield groups
            return
        bit = items[position]
        for j, group in enumerate(groups):
            yield from grow(position + 1, (*groups[:j], group | bit, *groups[j+1:]))
        yield from grow(position + 1, (*groups, bit))

    yield from grow(0, ())


def check_transform():
    for n in range(6):
        full = (1 << n) - 1
        for signed in (False, True):
            weights = [Fraction(0)] + [
                Fraction((m * m + 3 * m) % 17 - int(signed) * 8, 1 + m % 4)
                for m in range(1, full + 1)
            ]
            normalizers = fast_normalizers(weights)
            for target in range(full + 1):
                group_mass = defaultdict(Fraction)
                expected = 0
                for partition in partitions(target):
                    weight = prod(weights[block] for block in partition)
                    expected += weight
                    for block in partition:
                        group_mass[block] += weight
                assert normalizers[target] == expected
                zeta = [Fraction(0)] * (target + 1)
                for block in range(1, target + 1):
                    if block & target == block:
                        assert group_mass[block] == weights[block] * normalizers[target ^ block]
                        zeta[block] = weights[block] * normalizers[target ^ block]
                for index in range(n):
                    bit = 1 << index
                    for subset in range(target + 1):
                        if subset & target == subset and target & bit and not subset & bit:
                            zeta[subset] += zeta[subset | bit]
                for subset in range(1, target + 1):
                    if subset & target == subset:
                        brute = sum(weight for block, weight in group_mass.items()
                                    if block & subset == subset)
                        assert zeta[subset] == brute


def check_kernel():
    n = 3
    states = [
        tuple(zip(blocks, theta))
        for blocks in partitions((1 << n) - 1)
        for theta in product(range(2), repeat=len(blocks))
    ]
    base = [Fraction(1, 4), Fraction(3, 4)]
    weights = [0, 1, 4, 3, 0, 7, 2, 5]
    likelihood = {(i, v): Fraction((i * 3 + v) % 5, 5)
                  for i in range(n) for v in range(2)}
    prior = [prod(weights[block] * base[value] for block, value in state) for state in states]
    local = [
        [next(likelihood[i, value] for block, value in state if block & (1 << i))
         for i in range(n)]
        for state in states
    ]
    prior_total = sum(prior)
    prior = [prob / prior_total for prob in prior]
    posterior_weight = [p * prod(row) for p, row in zip(prior, local)]
    normalizer = sum(posterior_weight)
    posterior = [mass / normalizer for mass in posterior_weight]
    support = [x for x, prob in enumerate(posterior) if prob > 0]

    def check_transition(proposal, acceptance):
        accepted = [[proposal(x, y) * acceptance(x, y) for y in support] for x in support]
        kernel = [
            [a + (1 - sum(row) if x == y else 0) for y, a in zip(support, row)]
            for x, row in zip(support, accepted)
        ]
        for i, x in enumerate(support):
            assert all(p >= 0 for p in kernel[i])
            assert sum(kernel[i]) == 1
            for j, y in enumerate(support):
                assert posterior[x] * kernel[i][j] == posterior[y] * kernel[j][i]
        return accepted

    for i in range(n):
        bit = 1 << i
        retained = [
            tuple(sorted((b ^ (bit & b), v) for b, v in state if b != bit))
            for state in states
        ]
        mass = defaultdict(Fraction)
        for z, p in zip(retained, prior):
            mass[z] += p

        def proposal(x, y):
            if retained[x] != retained[y]:
                return Fraction(0)
            return prior[y] / mass[retained[x]]

        check_transition(proposal, lambda x, y: min(1, local[y][i] / local[x][i]))

    full = check_transition(lambda x, y: prior[y],
                            lambda x, y: min(1, prod(local[y]) / prod(local[x])))
    for row in full:
        assert all(p >= normalizer * posterior[y] for p, y in zip(row, support))


if __name__ == "__main__":
    check_transform()
    check_kernel()
    print("Exact rank, co-assignment, finite stationarity and prior refresh checks passed.")
