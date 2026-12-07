"""Independent uniformization and symmetry checks on synthetic state laws."""

from collections import deque
from fractions import Fraction as F
from itertools import product
from math import exp, pi

from verify import (
    N, RC, STATES, add, almost, construct_generator, diag, expm, eye, logm_small,
    mul, norm, scale, solve, tracesum, transpose,
)


def uniformized(generator, time):
    rate = max(-row[i] for i, row in enumerate(generator))
    transition = add(eye(N), scale(generator, 1 / rate))
    power = eye(N)
    weight = exp(-time * rate)
    result = scale(power, weight)
    for degree in range(1, 260):
        power = mul(power, transition)
        weight *= time * rate / degree
        result = add(result, scale(power, weight))
        if degree > time * rate and weight < 2e-16:
            return result
    raise AssertionError("uniformization tail did not converge")


def independently_count(symmetric, strand, distance):
    edges = {
        (a, b) for a, b in product(range(N), repeat=2)
        if sum(x != y for x, y in zip(STATES[a], STATES[b])) == distance
    }
    count = 0
    while edges:
        pending = deque([edges.pop()])
        while pending:
            a, b = pending.popleft()
            for neighbor in [(b, a)] * symmetric + [(RC[a], RC[b])] * strand:
                if neighbor in edges:
                    edges.remove(neighbor)
                    pending.append(neighbor)
        count += 1
    return count


def check_negative_lag():
    initial = tuple(F(i + 1, N * (N + 1) // 2) for i in range(N))
    q = construct_generator(initial, False, True, False, 13)
    parent = uniformized(q, 0.15)
    middle = mul(mul(transpose(uniformized(q, 0.03)), diag(initial)), parent)
    a = uniformized(q, 0.08)
    b = uniformized(q, 0.051)
    ratio, _ = solve(mul(middle, a), mul(middle, b))
    _, determinant = solve(ratio, eye(N))
    assert determinant > 1
    almost(ratio, expm(scale(q, 0.051 - 0.08)))
    almost(logm_small(ratio), scale(q, 0.051 - 0.08))
    assert abs((0.051 - 0.08) * tracesum(q)) > 0.1
    i, j = STATES.index("AA"), STATES.index("CC")
    assert q[i][j] == 0 and a[i][j] > 0


def check_commensurate():
    cycle = [STATES.index(label) for label in ("AA", "AC", "TT", "GT")]
    positions = {label: i for i, label in enumerate(cycle)}

    def generator(sign):
        q = [[F((a in positions) != (b in positions)) for b in range(N)] for a in range(N)]
        for i, a in enumerate(cycle):
            q[a][cycle[(i + sign) % 4]] += pi
        for a in range(N):
            q[a][a] = -sum(q[a])
        return q

    a, b = generator(1), generator(-1)
    for time in (0.5, 1, 2, 3):
        pa, pb = uniformized(a, time), uniformized(b, time)
        if time == 0.5:
            assert norm(add(pa, scale(pb, -1))) > 1e-4
        else:
            almost(pa, pb)


if __name__ == "__main__":
    assert [
        [independently_count(s, r, d) for d in (1, 2)]
        for s, r in ((True, False), (True, True), (False, True))
    ] == [[48, 72], [24, 42], [48, 78]]
    check_negative_lag()
    check_commensurate()
    print("Independent orbit traversal, negative lag and commensurate-time checks passed.")
