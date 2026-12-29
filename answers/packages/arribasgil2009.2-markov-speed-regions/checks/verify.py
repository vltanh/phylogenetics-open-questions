"""Exact checks for stationary regional fragment mixtures and rate recovery."""

from fractions import Fraction as F
from itertools import product
import json


STEPS = ((1, 1), (1, 1), (1, 0), (0, 1))


def boundary(rate_ratio, survival, decay):
    beta_scaled = (1 - decay) / (1 - rate_ratio * decay)
    u = rate_ratio * beta_scaled
    d = beta_scaled / (1 - survival)
    ordinary = (1 - rate_ratio, rate_ratio * survival, rate_ratio * (1 - survival))
    present = tuple((1 - u) * value for value in ordinary) + (u,)
    deleted = tuple(d * value for value in ordinary) + (1 - d,)
    return present, present, deleted, present


def mat_vec(mat, vec):
    return [sum(a * b for a, b in zip(row, vec)) for row in mat]


def row_vec(vec, mat):
    return mat_vec(list(zip(*mat)), vec)


def solve(mat, rhs):
    """Exact small Gaussian elimination for the visit formula and Hankel tests."""
    n = len(rhs)
    work = [list(row) + [value] for row, value in zip(mat, rhs)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if work[i][j])
        work[j], work[pivot] = work[pivot], work[j]
        scale = work[j][j]
        work[j] = [x / scale for x in work[j]]
        for i in range(n):
            if i != j:
                scale = work[i][j]
                work[i] = [a - scale * b for a, b in zip(work[i], work[j])]
    return [row[-1] for row in work]


def occupancy(boundary_rows):
    fast_inflow = boundary_rows[0][1:]
    transpose = [[int(a == b) - boundary_rows[b][a] for b in range(1, 4)]
                 for a in range(1, 4)]
    return (F(1), *solve(transpose, fast_inflow))


def reset_outer(equilibrium, eta):
    return [[(1 - eta) * int(i == j) + eta * mass for j, mass in enumerate(equilibrium)]
            for i in range(len(equilibrium))]


def stationary(region, boundary_rows, prolong):
    raw = {(i, a): mass * visits[a] / (1 - prolong[i][a])
           for i, mass in enumerate(region) for visits in [occupancy(boundary_rows[i])]
           for a in range(4)}
    total = sum(raw.values())
    return {s: val / total for s, val in raw.items()}


def transition(b, q, prolong, source, dest):
    i, a = source
    j, h = dest
    if h == 0:
        reset = b[i][a][0] * q[i][j]
    else:
        reset = b[i][a][h] if i == j else 0
    return (prolong[i][a] if source == dest else 0) + (1 - prolong[i][a]) * reset


def likelihood(b, q, prolong, initial, emission, first, second, compact):
    n, m = len(first), len(second)
    sites = tuple(initial)
    cells = {}
    entering = {}
    switches = [(i, j, weight) for i, row in enumerate(q)
                for j, weight in enumerate(row) if weight] if compact else ()
    for x in range(n + 1):
        for y in range(m + 1):
            f = {}
            for i, a in sites:
                dx, dy = STEPS[a]
                if x < dx or y < dy:
                    continue
                prev = x - dx, y - dy
                if prev == (0, 0):
                    arrival = initial[i, a]
                elif compact:
                    arrival = prolong[i][a] * cells[prev].get((i, a), 0) + entering[prev][i, a]
                else:
                    arrival = sum(cells[prev].get(j, 0) * transition(b, q, prolong, j, (i, a)) for j in sites)
                f[i, a] = arrival * (F(1, 2) if a >= 2 else (
                    emission[i][a] if first[x - 1] == second[y - 1] else 1 - emission[i][a]) / 2)
            cells[x, y] = f
            if compact:
                prior_exits = {s: f.get(s, 0) * (1 - prolong[s[0]][s[1]]) for s in sites}
                local = [[sum(prior_exits[i, a] * b[i][a][c] for a in range(4))
                          for c in range(4)] for i in range(len(q))]
                next_reg = [0] * len(q)
                for i, j, weight in switches:
                    next_reg[j] += local[i][0] * weight
                entering[x, y] = {(i, a): next_reg[i] if a == 0 else local[i][a] for i, a in sites}
    return sum(cells[n, m].values()) if n + m else F(1)


def match_probabilities(probabilities, region, eta, degree):
    q = reset_outer(region, eta)
    move = [[prob * q[i][j] for j, prob in enumerate(probabilities)] for i in range(len(q))]
    vector = [mass * p for mass, p in zip(region, probabilities)]
    result = []
    for _ in range(degree):
        result.append(sum(vector))
        vector = row_vec(vector, move)
    return result


def identify(probabilities, weights, eta):
    k = len(probabilities)
    f = match_probabilities(probabilities, weights, eta, 2 * k)
    h = []
    for i, moment in enumerate(f):
        h.append(moment - eta * sum(f[j] * h[i - 1 - j] for j in range(i)))
    nodes = [(1 - eta) * p for p in probabilities]
    for i, value in enumerate(h):
        assert value == sum(a * p * node ** i for a, p, node in zip(weights, probabilities, nodes))
    h_rule = solve([[h[i + j] for j in range(k)] for i in range(k)], [-h[i + k] for i in range(k)])
    for node in nodes:
        assert node ** k + sum(coef * node ** i for i, coef in enumerate(h_rule)) == 0
    recovered = solve([[node ** i for node in nodes] for i in range(k)], h[:k])
    assert [w / p for w, p in zip(recovered, probabilities)] == weights
    # Nonsingularity of the observable Hankel permits each coordinate solve.
    hankel = [[f[i + j] for j in range(k)] for i in range(k)]
    for i in range(k):
        target = [F(j == i) for j in range(k)]
        assert mat_vec(hankel, solve(hankel, target)) == target


def verify():
    words = [word for size in range(4) for word in product(range(2), repeat=size)]
    comparisons = 0
    rate_identifications = 0
    positive_indel_minors = 0
    for k in (1, 2, 3, 4):
        b = [boundary(F(1, 2), F(1, (i + 2) ** 2), F(1, i + 2)) for i in range(k)]
        q0 = [F(i + 1, sum(range(1, k + 1))) for i in range(k)]
        q = reset_outer(q0, F(3, 10))
        prolong = [(F(1, i + 3), *((F(2, i + 4),) * 3)) for i in range(k)]
        initial = stationary(q0, b, prolong)
        assert sum(initial.values()) == 1
        for state in initial:
            assert sum(transition(b, q, prolong, state, t) for t in initial) == 1
            assert sum(p * transition(b, q, prolong, s, state) for s, p in initial.items()) == initial[state]
        emissions = [(F(11 + i, 16), F(9 + i, 16)) for i in range(k)]
        for x, y in product(words, repeat=2):
            assert likelihood(b, q, prolong, initial, emissions, x, y, True) == likelihood(
                b, q, prolong, initial, emissions, x, y, False)
            comparisons += 1
        state_list = list(initial)
        success = [emissions[i][a] if a < 2 else 0 for i, a in state_list]
        move = [[transition(b, q, prolong, s, t) * e
                 for t, e in zip(state_list, success)] for s in state_list]
        forward_row = [initial[s] * e for s, e in zip(state_list, success)]
        seq = []
        for _ in range(2 * k - 1):
            seq.append(sum(forward_row))
            forward_row = row_vec(forward_row, move)
        hankel = [[seq[i + j] for j in range(k)] for i in range(k)]
        for r in range(k):
            unit = [F(i == r) for i in range(k)]
            assert mat_vec(hankel, solve(hankel, unit)) == unit
        positive_indel_minors += 1
        for eta in (F(1, 9), F(2, 5), F(4, 5)):
            identify([F(11 + i, 16) for i in range(k)], q0, eta)
            rate_identifications += 1
    return {'compressed_likelihood_comparisons': comparisons,
            'distinct_region_model_sizes': 4, 'observable_rate_recoveries': rate_identifications,
            'positive_indel_hankel_minors': positive_indel_minors}


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2, sort_keys=True))
