"""Exact equal-law quartet and an independent bottleneck stretch check."""

from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from verify import solve


def informative_masks():
    """Active edges for characters of the four-state group on split 01|23."""
    masks = set()
    for a, b, c in product(range(4), repeat=3):
        d = a ^ b ^ c
        edges = (a, b, c ^ d, c, d)
        mask = tuple(i for i, label in enumerate(edges) if label)
        if mask:
            masks.add(mask)
    return tuple(sorted(masks))


def moment_matrix(decays, powers, center, masks):
    coefficients = [prod(decays[i] for i in mask) for mask in masks]
    assert len(set(coefficients)) == len(coefficients)
    return [[Q(1)] * len(powers), [Q(p, center) for p in powers],
            *([d ** p for p in powers] for d in coefficients)]


def conditional_entry(correlation, a, b):
    return (1 + (3 if a == b else -1) * correlation) / 4


def quartet_law(decays, weights, powers):
    law = dict.fromkeys(product(range(4), repeat=4), Q(0))
    for weight, power in zip(weights, powers):
        transition = tuple(tuple(tuple(conditional_entry(d ** power, i, j) for j in range(4))
                                 for i in range(4)) for d in decays)
        a, b, inner, c, d = transition
        for pattern in law:
            i, j, k, l = pattern
            value = sum(a[u][i] * b[u][j] * inner[u][v] * c[v][k] * d[v][l]
                        for u, v in product(range(4), repeat=2))
            law[pattern] += weight * value / 4
    return law


def tree_pair_decays(decays):
    a, b, inner, c, d = decays
    return {(0, 1): a*b, (0, 2): a*inner*c, (0, 3): a*inner*d,
            (1, 2): b*inner*c, (1, 3): b*inner*d, (2, 3): c*d}


def stretch_squared(decays):
    pairs = tree_pair_decays(decays)
    similarity = [[Q(1) if i == j else pairs[tuple(sorted((i,j)))]
                   for j in range(4)] for i in range(4)]
    for k, i, j in product(range(4), repeat=3):
        similarity[i][j] = max(similarity[i][j], min(similarity[i][k], similarity[k][j]))
    def log(q):
        return (Decimal(q.numerator) / Decimal(q.denominator)).ln()
    with localcontext() as ctx:
        ctx.prec = 125
        free = max(log(pairs[i,j]) / log(similarity[i][j]) for i, j in combinations(range(4), 2))
        cross_max = max(pairs[i,j] for i, j in product((0,1), (2,3)))
        rooted = log(min(pairs.values())) / log(cross_max)
    return free, rooted


def main():
    masks = informative_masks()
    size = len(masks) + 2
    center = 2 * (size - 1)
    powers = tuple(range(center - size + 1, center + size, 2))
    baseline = (Q(8,9), Q(5,6), Q(81,82), Q(4,5), Q(7,10))
    changed = (baseline[0] - Q(1, 2**128), *baseline[1:])
    equal_weights = [Q(1, size)] * size
    target = [sum(row) / size for row in moment_matrix(baseline, powers, center, masks)]
    changed_matrix = moment_matrix(changed, powers, center, masks)
    fit = solve(changed_matrix, target)
    assert min(fit) > 0 and sum(fit) == 1
    assert sum(w * Q(p, center) for w, p in zip(fit, powers)) == 1
    assert [sum(x*w for x, w in zip(row, fit)) for row in changed_matrix] == target
    law = quartet_law(baseline, equal_weights, powers)
    assert min(law.values()) > 0 and sum(law.values()) == 1
    assert law == quartet_law(changed, fit, powers)
    before, after = stretch_squared(baseline), stretch_squared(changed)
    assert all(a - b > Decimal('1e-42') for a,b in zip(before,after))
    print('PASS: equal exact quartet laws on a fixed positive binary tree with different free and rooted stretches')


if __name__ == '__main__':
    main()
