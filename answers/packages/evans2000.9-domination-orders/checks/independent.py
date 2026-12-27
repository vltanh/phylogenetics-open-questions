"""Verify the examples from direct leaf likelihoods and an exact garbling."""

from fractions import Fraction
from itertools import product
from math import prod

from verify import P, Q, U, V, hinge, posterior_from_counts


def leaf_likelihoods(degrees, rho):
    """Sum over internal spin assignments, retaining individual leaf observations."""
    parent = tuple(i for i, size in enumerate(degrees) for _ in range(size))

    def edge(a, b):
        return (1 + rho * a * b) / 2

    pairs = {}
    for labels in product((-1, 1), repeat=len(parent)):
        likelihoods = []
        for root in (1, -1):
            mass = 0
            for middle in product((-1, 1), repeat=len(degrees)):
                mass += prod(edge(root, spin) for spin in middle) * prod(
                    edge(middle[j], leaf) for j, leaf in zip(parent, labels, strict=True)
                )
            likelihoods.append(mass)
        pairs[labels] = tuple(likelihoods)
    assert tuple(map(sum, zip(*pairs.values()))) == (1, 1)
    return pairs


def posterior_atoms(rows, absolute=False):
    atoms = {}
    for plus, minus in rows.values():
        if plus + minus == 0:
            continue
        mean = (plus - minus) / (plus + minus)
        if absolute:
            mean = abs(mean)
        atoms[mean] = atoms.get(mean, Fraction()) + (plus + minus) / 2
    return atoms


def take_slice(atoms, left, size):
    right = left + size
    length = Fraction()
    output = {}
    for x, w in sorted(atoms.items()):
        shared = max(Fraction(), min(right, length + w) - max(left, length))
        if shared > 0:
            output[x] = shared
        length += w
    return output


def martingale_coupling(source, target):
    """Find a quantile slice of the required mass and mean for each target atom."""
    residual = dict(source)
    columns = {}
    for y, size in sorted(target.items()):
        knots = {Fraction(), sum(residual.values()) - size}
        endpoint = Fraction()
        for x in sorted(residual):
            endpoint += residual[x]
            for break_at in (endpoint, endpoint - size):
                if 0 <= break_at <= sum(residual.values()) - size:
                    knots.add(break_at)

        def moment(left):
            return sum(x * w for x, w in take_slice(residual, left, size).items())

        desired = y * size
        ordered = sorted(knots)
        assert moment(ordered[0]) <= desired <= moment(ordered[-1])
        left = ordered[0]
        for lower, upper in zip(ordered, ordered[1:]):
            lo, hi = moment(lower), moment(upper)
            if lo <= desired <= hi:
                left = lower if lo == hi else lower + (upper - lower) * (desired - lo) / (hi - lo)
                break
        columns[y] = take_slice(residual, left, size)
        assert sum(columns[y].values()) == size
        assert sum(x * w for x, w in columns[y].items()) == desired
        for x, w in columns[y].items():
            residual[x] -= w
            if residual[x] == 0:
                del residual[x]
    assert not residual
    return columns


def check_garbling():
    rate = Fraction(1, 2)
    rows_u, rows_v = (leaf_likelihoods(tree, rate) for tree in (U, V))
    atoms_u, atoms_v = map(posterior_atoms, (rows_u, rows_v))
    columns = martingale_coupling(atoms_u, atoms_v)
    # The conditional law on full observations within a posterior class is
    # independent of the root sign. Restore it after using the posterior kernel.
    observed_means = {}
    for key, (plus, minus) in rows_v.items():
        observed_means[key] = (plus - minus) / (plus + minus)
    output_rows = {key: [Fraction(), Fraction()] for key in rows_v}
    for plus, minus in rows_u.values():
        x = (plus - minus) / (plus + minus)
        row_total = Fraction()
        for key, masses in rows_v.items():
            y = observed_means[key]
            entry = columns[y].get(x, Fraction()) / atoms_u[x] * sum(masses) / (2 * atoms_v[y])
            assert entry >= 0
            row_total += entry
            output_rows[key][0] += entry * plus
            output_rows[key][1] += entry * minus
        assert row_total == 1
    assert {key: tuple(weights) for key, weights in output_rows.items()} == rows_v


def check_crossing():
    for rho in map(Fraction, ("1/64", "1/5", "1/2", "3/4", "63/64")):
        balanced, unbalanced = (posterior_atoms(leaf_likelihoods(tree, rho), True) for tree in (P, Q))
        assert balanced == posterior_from_counts(P, rho)
        assert unbalanced == posterior_from_counts(Q, rho)
        r = rho**2
        threshold = 2 * r / (1 + r)
        assert hinge(balanced, threshold) - hinge(unbalanced, threshold) == -r**2 * (1-r)**2 / (2*(1+r))
        largest_unbalanced = max(unbalanced)
        assert largest_unbalanced == 4 * r / (1 + r)**2
        assert hinge(balanced, largest_unbalanced) > 0 == hinge(unbalanced, largest_unbalanced)


if __name__ == "__main__":
    check_crossing()
    check_garbling()
