"""Exact finite tests for a homology likelihood with categorical observations."""

from fractions import Fraction as Q
from itertools import product
from random import Random

STATES = tuple(product((0, 1), repeat=2))


def categorical(rng, n):
    weights = [rng.randrange(1, 10) for _ in range(n)]
    return tuple(Q(x, sum(weights)) for x in weights)


def decayed(stationary, decay, a, b, distance):
    z = decay ** distance
    return z * (a == b) + (1 - z) * stationary[b]


def model(p_a, p_b, z_a, z_b):
    pi = tuple(p_a[a] * p_b[b] for a, b in STATES)
    def kernel(t, x, y):
        return (decayed(p_a, z_a, x[0], y[0], t)
                * decayed(p_b, z_b, x[1], y[1], t))
    modes = tuple(tuple((a - p_a[1]) ** i * (b - p_b[1]) ** j for a, b in STATES)
                  for i, j in ((1, 0), (0, 1), (1, 1)))
    return pi, kernel, modes, (z_a, z_b, z_a * z_b)


def inner(pi, x, y):
    return sum(p * a * b for p, a, b in zip(pi, x, y))


def ancestor_sum(pi, kernel, left, right, u, v):
    return sum(
        pi[i] * sum(kernel(left, root, tip) * value for tip, value in zip(STATES, u))
        * sum(kernel(right, root, tip) * value for tip, value in zip(STATES, v))
        for i, root in enumerate(STATES)
    )


def joint_sum(pi, kernel, distance, u, v):
    return sum(pi[i] * u[i] * kernel(distance, a, b) * v[j]
               for i, a in enumerate(STATES) for j, b in enumerate(STATES))


def run():
    rng = Random(276)
    cases = 0
    normalization = 0
    times = (2, 4, 5)
    for _ in range(80):
        p_a, p_b = categorical(rng, 2), categorical(rng, 2)
        z_a, z_b = (Q(rng.randrange(1, 6), 6) for _ in range(2))
        pi, kernel, modes, z_modes = model(p_a, p_b, z_a, z_b)
        one = (Q(1),) * len(STATES)
        noise_to_left = tuple(categorical(rng, 3) for _ in STATES)
        noise_to_right = tuple(categorical(rng, 3) for _ in STATES)
        possible_left = tuple(zip(*noise_to_left))
        possible_right = tuple(zip(*noise_to_right))
        distances = categorical(rng, len(times))
        seq_alternative = tuple(categorical(rng, 3) for _ in times)
        seq_null = categorical(rng, 3)
        null_expectation = Q(0)
        for X in range(3):
            sequence_mass = sum(p * row[X] for p, row in zip(distances, seq_alternative))
            posterior_time = tuple(p * row[X] / sequence_mass
                                   for p, row in zip(distances, seq_alternative))
            moment = tuple(sum(prob * z ** t for prob, t in zip(posterior_time, times))
                           for z in z_modes)
            for u in possible_left:
                mu_u = inner(pi, u, one)
                prediction_total = Q(0)
                for v in possible_right:
                    mu_v = inner(pi, v, one)
                    explicit = sum(w * ancestor_sum(pi, kernel, t - 1, 1, u, v)
                                   for w, t in zip(posterior_time, times))
                    pair = sum(w * joint_sum(pi, kernel, t, u, v)
                               for w, t in zip(posterior_time, times))
                    assert explicit == pair
                    delta = sum(r * inner(pi, u, basis) * inner(pi, v, basis)
                                / inner(pi, basis, basis) for r, basis in zip(moment, modes))
                    assert pair == mu_u * mu_v + delta
                    assert delta ** 2 <= max(moment) ** 2 * (
                        inner(pi, u, u) - mu_u ** 2
                    ) * (inner(pi, v, v) - mu_v ** 2)
                    assert all(joint_sum(pi, kernel, t, u, one) == mu_u
                               and joint_sum(pi, kernel, t, one, v) == mu_v for t in times)
                    joint_bf = sequence_mass * pair / (seq_null[X] * mu_u * mu_v)
                    null_expectation += seq_null[X] * mu_u * mu_v * joint_bf
                    prediction_total += pair / mu_u
                    cases += 1
                assert prediction_total == 1
        assert null_expectation == 1
        normalization += 1
    print(f"{cases} exact joint likelihood/spectral comparisons; {normalization} joint calibrations")


if __name__ == "__main__":
    run()
