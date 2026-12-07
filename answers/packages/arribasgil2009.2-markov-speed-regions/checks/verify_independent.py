"""Check the source transition, stationary-prefix path sum and speed recovery."""

from fractions import Fraction as Q
from itertools import permutations, product
from math import isqrt, lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify as reference


def source_transition(speed, retention, decay, anchor_mean, fast_mean):
    beta = (1 - decay) / (1 - speed * decay)
    live = 1 - speed * beta
    gone = beta / (1 - retention)
    anchor = 1 / anchor_mean
    fast = 1 / fast_mean
    return (
        ((1 - speed) * live * anchor + 1 - anchor,
         anchor * live * speed * retention,
         anchor * live * speed * (1 - retention),
         anchor * speed * beta),
        (fast * live * (1 - speed), fast * live * speed * retention + 1 - fast,
         fast * live * speed * (1 - retention), fast * speed * beta),
        (fast * (1 - speed) * gone, fast * speed * retention * gone,
         fast * speed * beta + 1 - fast, fast * (1 - gone)),
        (fast * live * (1 - speed), fast * live * speed * retention,
         fast * live * speed * (1 - retention), fast * speed * beta + 1 - fast),
    )


def determinant(rows):
    idx = range(len(rows))
    value = 0
    for order in permutations(idx):
        sign = (-1) ** sum(order[i] > order[j] for i in idx for j in range(i + 1, len(idx)))
        term = Q(sign)
        for i in idx:
            term *= rows[i][order[i]]
        value += term
    return value


def cramer(mat, rhs):
    det = determinant(mat)
    assert det
    return [determinant([[rhs[i] if j == replace else mat[i][j] for j in range(len(mat))]
                         for i in range(len(mat))]) / det for replace in range(len(mat))]


def compare_path_sums():
    rates = [(Q(1, 2), Q(1, 4), Q(1, 2)), (Q(1, 2), Q(1, 9), Q(1, 3))]
    means = [(Q(2), Q(3)), (Q(3), Q(4))]
    kernel = [source_transition(*r, *m) for r, m in zip(rates, means)]
    boundary = [reference.boundary(*r) for r in rates]
    continuations = [(1 - 1 / a, *((1 - 1 / f,) * 3)) for a, f in means]
    outer = ((Q(3, 4), Q(1, 4)), (Q(1, 2), Q(1, 2)))
    initial = reference.stationary((Q(2, 3), Q(1, 3)), boundary, continuations)
    emissions = ((Q(3, 4), Q(5, 8)), (Q(7, 8), Q(3, 4)))
    for i in range(2):
        for a, b in product(range(4), repeat=2):
            actual = reference.transition([boundary[i]], [[Q(1)]], [continuations[i]], (0, a), (0, b))
            assert actual == kernel[i][a][b]

    def move(source, dest):
        i, a = source
        j, b = dest
        if b == 0:
            hold = continuations[i][a] if a == 0 else Q(0)
            return (kernel[i][a][0] - hold) * outer[i][j] + (hold if i == j else 0)
        return kernel[i][a][b] if i == j else Q(0)

    assert all(sum(move(s, t) for t in initial) == 1 for s in initial)
    assert all(sum(initial[s] * move(s, t) for s in initial) == initial[t] for t in initial)

    def path_sum(left, right, prior=None):
        if not left and not right:
            return Q(1)
        value = Q(0)
        for state, mass in initial.items():
            i, a = state
            if a == 2 and left:
                contribution = path_sum(left[1:], right, state) / 2
            elif a == 3 and right:
                contribution = path_sum(left, right[1:], state) / 2
            elif a < 2 and left and right:
                success = emissions[i][a]
                contribution = path_sum(left[1:], right[1:], state) * (
                    success if left[0] == right[0] else 1 - success) / 2
            else:
                continue
            value += contribution * (mass if prior is None else move(prior, state))
        return value

    words = [word for size in range(3) for word in product((0, 1), repeat=size)]
    for left, right in product(words, repeat=2):
        assert path_sum(left, right) == reference.likelihood(
            boundary, outer, continuations, initial, emissions, left, right, True)


def factors(n):
    return {v for d in range(1, isqrt(n) + 1) if n % d == 0 for v in (d, n // d)}


def recover(observed, eta):
    degree = len(observed) // 2
    point_moments = []
    for i, value in enumerate(observed):
        point_moments.append(value - eta * sum(
            observed[j] * point_moments[i - 1 - j] for j in range(i)))
    coeff = cramer([[point_moments[i + j] for j in range(degree)] for i in range(degree)],
                   [-point_moments[degree + i] for i in range(degree)]) + [Q(1)]
    denom = lcm(*(q.denominator for q in coeff))
    candidates = {Q(a, b) for a in factors(abs(int(coeff[0] * denom))) for b in factors(denom)}
    roots = sorted(x for x in candidates if sum(c * x ** n for n, c in enumerate(coeff)) == 0)
    assert len(roots) == degree
    weighted = cramer([[x ** n for x in roots] for n in range(degree)], point_moments[:degree])
    return [(x / (1 - eta), w * (1 - eta) / x) for x, w in zip(roots, weighted)]


def compare_recovery():
    probabilities = [Q(5, 8), Q(3, 4), Q(7, 8)]
    weights = [Q(1, 5), Q(1, 2), Q(3, 10)]
    eta = Q(1, 4)
    dimension = len(probabilities)

    def observed(length):
        total = Q(0)
        for trajectory in product(range(dimension), repeat=length):
            i = trajectory[0]
            mass = weights[i] * probabilities[i]
            for j in trajectory[1:]:
                mass *= ((1 - eta) * (i == j) + eta * weights[j]) * probabilities[j]
                i = j
            total += mass
        return total

    moments = [observed(j + 1) for j in range(2 * dimension)]
    assert moments == reference.match_probabilities(probabilities, weights, eta, 2 * dimension)
    assert determinant([[moments[i + j] for j in range(dimension)]
                        for i in range(dimension)]) > 0
    assert recover(moments, eta) == list(zip(probabilities, weights))


if __name__ == "__main__":
    compare_path_sums()
    compare_recovery()
    print("Source transition rows, exact prefix path sums and moment-only parameter recovery passed")
