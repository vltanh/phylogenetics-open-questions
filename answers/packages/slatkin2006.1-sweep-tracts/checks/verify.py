"""Exact covariance and two-state capture transform checks."""
from fractions import Fraction as Q
from itertools import product


def capture_transform(a, beta, delta, z, state):
    """One-sided tract Laplace transform, conditional on focal neutral state."""
    a, beta, delta, z = map(Q, (a, beta, delta, z))
    if min(a, beta, delta) <= 0 or z < 0 or state not in (0, 1):
        raise ValueError("Provide positive rates, a nonnegative argument, and a Boolean state")
    mixing = beta + delta
    p = delta / mixing
    return (
        a / (a + z) * (1 - z * p / (beta + z))
        - z / (beta + z) * a * (state - p) / (a + z + mixing)
    )


def overlay_covariance(p, neutral_joint, capture_x, capture_y, capture_joint):
    """Covariance from neutral and independent capture two-site marginals."""
    return (
        (1 - capture_x - capture_y + capture_joint) * (neutral_joint - p * p)
        + (1 - p) ** 2 * (capture_joint - capture_x * capture_y)
    )


def solve_resolvent(mass, beta, delta, observables):
    """Solve (mass * I - Q)x = observables for the two-state generator Q."""
    determinant = (mass + delta) * (mass + beta) - delta * beta
    f0, f1 = observables
    return (
        ((mass + beta) * f0 + delta * f1) / determinant,
        (beta * f0 + (mass + delta) * f1) / determinant,
    )


def check_markov():
    numerators = (Q(1, 5), Q(1), Q(3))
    checked = 0
    for a, beta, delta in product(numerators, repeat=3):
        for z in (Q(0), *numerators):
            inverse = solve_resolvent(a + z, beta, delta, (1, beta / (beta + z)))
            for i in (0, 1):
                assert capture_transform(a, beta, delta, z, i) == a * inverse[i]
                checked += 1
        # Differentiate the independent matrix expression at z=0.
        base = solve_resolvent(a, beta, delta, (1, 1))
        rate_derivative = solve_resolvent(a, beta, delta, base)
        obs_derivative = solve_resolvent(a, beta, delta, (0, 1 / beta))
        mu = tuple(a * (s + t) for s, t in zip(rate_derivative, obs_derivative))
        mixing, p = beta + delta, delta / (beta + delta)
        assert mu[1] - 1 / beta == mixing / (a * (a + mixing))
        assert (1 - p) * mu[0] + p * mu[1] - p / beta == 1 / a
    print(f"{checked} exact Markov transforms and 27 mean checks")


def two_binary_masses(a, b, both):
    return {(0, 0): 1 - a - b + both, (0, 1): b - both,
            (1, 0): a - both, (1, 1): both}


def check_covariance():
    probabilities = (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1))
    checked = 0
    for p, px, py in product(probabilities, repeat=3):
        for p11 in (max(0, 2 * p - 1), p * p, p):
            neutral = two_binary_masses(p, p, p11)
            for c11 in (max(0, px + py - 1), px * py, min(px, py)):
                capture = two_binary_masses(px, py, c11)
                mean_left = mean_right = joint = Q(0)
                for (i, j), q in neutral.items():
                    for (x, y), r in capture.items():
                        left, right = int(i or x), int(j or y)
                        mean_left += q * r * left
                        mean_right += q * r * right
                        joint += q * r * left * right
                assert mean_left == p + (1 - p) * px
                assert mean_right == p + (1 - p) * py
                assert joint - mean_left * mean_right == overlay_covariance(p, p11, px, py, c11)
                checked += 1
    print(f"{checked} exact joint concordance and covariance comparisons")


if __name__ == "__main__":
    check_markov()
    check_covariance()
