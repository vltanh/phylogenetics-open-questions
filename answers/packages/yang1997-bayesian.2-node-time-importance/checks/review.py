"""Exact checks for binary clock patterns and defensive importance weights."""

from fractions import Fraction as F
from itertools import product

from importance import ordered_coordinates, tilt_moments


def transition(a, b, attenuation):
    return (1 + (1 if a == b else -1) * attenuation) / 2


def trio_law():
    """Compare the published site formula to rooted hidden-state enumeration."""
    for pendant, between in product((F(1, 5), F(1, 2), F(4, 5)), repeat=2):
        root_to_tip = between * pendant
        weights = []
        for a, b, c in product((0, 1), repeat=3):
            enumeration = sum(
                F(1, 2) * transition(root, sister_parent, between)
                * transition(root, c, root_to_tip)
                * transition(sister_parent, a, pendant)
                * transition(sister_parent, b, pendant)
                for root, sister_parent in product((0, 1), repeat=2)
            )
            signs = (1 - 2 * a, 1 - 2 * b, 1 - 2 * c)
            law = F(1, 8) * (
                1 + signs[0] * signs[1] * pendant**2
                + signs[0] * signs[2] * root_to_tip**2
                + signs[1] * signs[2] * root_to_tip**2
            )
            assert enumeration == law
            if a != b:
                assert law == (1 - pendant**2) / 8
            weights.append(law)
        assert sum(weights) == 1


def defensive_moments():
    # Finite joint space with a hyperparameter and two conditional coordinates.
    prior = (F(1, 6), F(1, 3), F(1, 12), F(5, 12))
    reference = (1, 2, 5, 8)
    multipliers = (F(99, 100), F(101, 100), F(1), F(1))
    likelihood = tuple(value * ratio for value, ratio in zip(reference, multipliers, strict=True))
    z0 = sum(p * value for p, value in zip(prior, reference, strict=True))
    z = sum(p * value for p, value in zip(prior, likelihood, strict=True))
    guide = tuple(p * value / z0 for p, value in zip(prior, reference, strict=True))
    delta = F(1, 8)
    proposal = tuple(delta * p + (1 - delta) * g for p, g in zip(prior, guide, strict=True))
    weighted = tuple(p * value / q for p, value, q in zip(prior, likelihood, proposal, strict=True))
    assert sum(q * value for q, value in zip(proposal, weighted, strict=True)) == z
    assert sum(q * value**2 for q, value in zip(proposal, weighted, strict=True)) <= (
        sum(p * value**2 for p, value in zip(prior, likelihood, strict=True)) / delta
    )

    def relative(candidate, values, evidence):
        return sum((p * v)**2 / q / evidence**2
                   for p, v, q in zip(prior, values, candidate, strict=True)) - 1

    ratio = max(multipliers) / min(multipliers)
    guide_bound = (ratio - 1)**2 / (4 * ratio)
    prior_bound = (1 + relative(prior, reference, z0)) / ratio**2 - 1
    assert relative(guide, likelihood, z) <= guide_bound < prior_bound
    assert prior_bound <= relative(prior, likelihood, z)
    assert relative(proposal, likelihood, z) < relative(prior, likelihood, z)
    # The joint likelihood tilt need not preserve the hyperparameter marginal.
    assert sum(guide[:2]) != sum(prior[:2])


def several_ordered_coordinates():
    ratios = [F(3, 7), F(2, 3), F(7, 10)]
    u = ordered_coordinates(ratios)
    assert u == [F(1, 5), F(7, 15), F(7, 10)]
    assert [x / y for x, y in zip(u, u[1:] + [1], strict=True)] == ratios
    # Exponents (1, 0, 2) on ordered ages become (1, 1, 3) on ratios.
    assert u[0] * u[2]**2 == ratios[0] * ratios[1] * ratios[2]**3
    average, variance = tilt_moments((1, 0, 2))
    assert (average, variance) == (F(1, 6), F(1))


if __name__ == "__main__":
    trio_law()
    defensive_moments()
    several_ordered_coordinates()
    print("Exact clock patterns, ordered moments and defensive mixture calculations passed.")
