"""Compute exact Fisher ray comparisons at four- and five-taxon unresolved laws."""

from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random


def spectrum(states, leaves, grouping, parameters, patterns):
    """Each fixed subtree is a leaf, except for a possible final cherry."""
    attached = ((0,), (1,), (2,), tuple(range(3, leaves)))
    n = leaves + (leaves == 5)
    assert len(parameters) == n + 1
    transitions = [
        tuple(tuple((1 - fidelity) / states + (fidelity if i == j else 0)
                    for j in range(states)) for i in range(states))
        for fidelity in parameters
    ]
    pendant, internal = transitions[:-1], transitions[-1]
    output = []
    for pattern in patterns:
        profiles = []
        for a in range(states):
            entries = []
            for i, group in enumerate(attached):
                if len(group) == 1:
                    j = group[0]
                    entries.append(pendant[j][a][pattern[j]])
                else:
                    entries.append(sum(
                        pendant[leaves][a][b] *
                        prod(pendant[j][b][pattern[j]] for j in group)
                        for b in range(states)
                    ))
            profiles.append(entries)
        output.append(sum(
            prod(profiles[a][i] for i in grouping) * internal[a][b] *
            prod(profiles[b][i] for i in range(4) if i not in grouping)
            for a, b in product(range(states), repeat=2)
        ) / states)
    assert sum(output) == 1
    return output


def solve(matrix, rhs):
    rows = [list(row) + [value] for row, value in zip(matrix, rhs, strict=True)]
    for i, row in enumerate(rows):
        j = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[i], rows[j] = rows[j], row
        pivot = rows[i][i]
        rows[i] = [v / pivot for v in rows[i]]
        for j, other in enumerate(rows):
            if j != i:
                multiplier = other[i]
                rows[j] = [v - multiplier * u for v, u in zip(other, rows[i], strict=True)]
    return [row[-1] for row in rows]


def affine_difference(a, b):
    return [x - y for x, y in zip(a, b, strict=True)]


def audit(states, leaves, fixed):
    splits = [(0, 1), (0, 2), (0, 3)]
    patterns = tuple(product(range(states), repeat=leaves))
    star = spectrum(states, leaves, splits[0], fixed + (Fraction(1),), patterns)

    def inner(a, b):
        return sum(x * y / p for x, y, p in zip(a, b, star, strict=True))

    directions = []
    for i in range(len(fixed)):
        at_zero = fixed[:i] + (Fraction(0),) + fixed[i + 1:] + (Fraction(1),)
        at_one = fixed[:i] + (Fraction(1),) + fixed[i + 1:] + (Fraction(1),)
        directions.append(affine_difference(
            spectrum(states, leaves, splits[0], at_one, patterns),
            spectrum(states, leaves, splits[0], at_zero, patterns),
        ))
    gram = [[inner(v, u) for u in directions] for v in directions]
    residuals = []
    for split in splits:
        assert spectrum(states, leaves, split, fixed + (Fraction(1),), patterns) == star
        target = affine_difference(
            spectrum(states, leaves, split, fixed + (Fraction(0),), patterns), star
        )
        weights = solve(gram, [inner(target, u) for u in directions])
        residual = [
            v - sum(weight * u for weight, u in zip(weights, ds, strict=True))
            for v, ds in zip(target, zip(*directions), strict=True)
        ]
        assert all(inner(residual, u) == 0 for u in directions)
        residuals.append(residual)

    angles = []
    for a, b in combinations(residuals, 2):
        aa, ab, bb = inner(a, a), inner(a, b), inner(b, b)
        assert aa > 0 and bb > 0 and aa * bb > ab**2
        # The exact test -1 < c < 1 proves, in either sign case,
        # (1-c)/2 < 1-max(0,c)^2 without numerical square roots.
        angles.append(float(ab) / (float(aa * bb)**0.5))
    return angles


def main():
    rng = Random(20261203)
    trials = 0
    for states, leaves, n in ((2, 4, 20), (2, 5, 10), (4, 4, 10), (4, 5, 3)):
        count = leaves + (leaves == 5)
        example = None
        for i in range(n):
            fixed = tuple(Fraction(rng.randrange(1, 10), 10) for _ in range(count))
            example = audit(states, leaves, fixed)
            trials += 1
        print(f"{n} exact checks, {states} states, {leaves} leaves, "
              f"last angle cosines {[round(c, 6) for c in example]}")
    print(f"{trials} background laws and {trials * 3} strict angle checks")


if __name__ == "__main__":
    main()
