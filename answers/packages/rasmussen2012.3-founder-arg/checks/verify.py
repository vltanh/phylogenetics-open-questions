"""Exact rational comparisons for finite ancestry kernels and bridge weights."""
from collections import defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial


def moves(state, coalescence, cuts):
    result = defaultdict(F)
    for i, j in combinations(range(len(state)), 2):
        pool, first = state[i]
        other, second = state[j]
        if pool == other:
            remaining = [item for k, item in enumerate(state) if k not in (i, j)]
            target = tuple(sorted(remaining + [(pool, first | second)]))
            result[target] += coalescence[pool]
    for i, (pool, mask) in enumerate(state):
        for cut, rate in enumerate(cuts[pool], start=1):
            left = mask & ((1 << cut) - 1)
            right = mask ^ left
            if left and right and rate:
                target = tuple(sorted(state[:i] + state[i+1:] + ((pool, left), (pool, right))))
                result[target] += rate
    return dict(result)


def reachable(start, coalescence, cuts):
    pending = deque([start])
    generator = {}
    while pending:
        state = pending.popleft()
        if state not in generator:
            row = moves(state, coalescence, cuts)
            pending.extend(row)
            generator[state] = row | {state: -sum(row.values())}
    return generator


def multiply_row(row, matrix):
    result = defaultdict(F)
    for state, value in row.items():
        for target, entry in matrix[state].items():
            result[target] += value * entry
    return dict(result)


def power_series_row(matrix, start, time, order):
    result = defaultdict(F, {start: F(1)})
    term = {start: F(1)}
    for n in range(1, order + 1):
        term = {state: p * time / n for state, p in multiply_row(term, matrix).items()}
        for state, p in term.items():
            result[state] += p
    return dict(result)


def uniformized(generator, start, time, order):
    omega = max(-row[state] for state, row in generator.items())
    if not omega:
        return {start: F(1)}, omega
    step = {state: {target: rate / omega + (state == target) for target, rate in row.items()}
            for state, row in generator.items()}
    assert all(sum(row.values()) == 1 and all(entry >= 0 for entry in row.values())
               for row in step.values())
    return power_series_row(step, start, time * omega, order), omega


def check_two_sites():
    start, founder = ((0, 3), (0, 3)), ((0, 3),)
    n_cases = 0
    for coal, cut in [(F(1), F(1, 2)), (F(2), F(3, 4)), (F(3, 4), F(2))]:
        rates = {0: coal}
        full = reachable(start, rates, {0: [cut]})
        kingman = reachable(start, rates, {0: [F(0)]})
        assert len(full) == 9 and len(kingman) == 2
        assert moves(founder, rates, {0: [cut]}) == {((0, 1), (0, 2)): cut}
        for u in [F(1, 4), F(1, 2), F(3, 4)]:
            target = cut * u * (1 - u) / 2
            for bits in range(9, 13):
                t = F(1, 2 ** bits)
                cdfs = []
                for q in [full, kingman]:
                    early = power_series_row(q, start, t * u, 12)
                    end = power_series_row(q, start, t, 12)[founder]
                    joint = sum(p * power_series_row(q, state, t * (1-u), 12).get(founder, 0)
                                for state, p in early.items()
                                if sum(bool(mask & 1) for _, mask in state) == 1)
                    cdfs.append(joint / end)
                    raw, omega = uniformized(q, start, t, 12)
                    scale = sum((-omega*t)**n / factorial(n) for n in range(13))
                    assert abs(raw[founder] * scale - end) < F(1, 10**21)
                assert abs((cdfs[0] - cdfs[1]) / t - target) < F(1, 50) * target
                n_cases += 1
    return n_cases


def check_boundary_bridge():
    # Three carriers in two pools. Merge the pools and then add one founder.
    x = ((0, 3), (0, 3), (1, 3))
    t = F(1, 4)
    cuts = {0: [F(1, 2)], 1: [F(0)]}
    coal = {0: F(1), 1: F(1)}
    row0, omega0 = uniformized(reachable(x, coal, cuts), x, t, 4)
    mapped = {state: tuple(sorted((0, mask) for _, mask in (*state, (0, 3))))
              for state in row0}
    q = {}
    for state in set(mapped.values()):
        q.update(reachable(state, coal, cuts))
    founder = ((0, 3),)
    # Use the same uniformization rate for every possible second-slice start.
    continuation = {state: uniformized(q, state, t, 4)[0].get(founder, F(0)) for state in q}
    h = sum(entry * continuation[mapped[state]] for state, entry in row0.items())
    assert h > 0 and omega0 > 0
    bridge = {state: entry * continuation[mapped[state]] / h for state, entry in row0.items()}
    assert sum(bridge.values()) == 1
    # Independently enumerate possible ordered pairs of virtual counts.
    omega1 = max(-row[state] for state, row in q.items())
    exact = F(0)
    q0 = reachable(x, coal, cuts)
    for i, j in product(range(5), repeat=2):
        through_i, _ = uniformized(q0, x, t, i)
        before_i = uniformized(q0, x, t, i-1)[0] if i else {}
        for state, mass in through_i.items():
            after = mapped[state]
            through_j = uniformized(q, after, t, j)[0].get(founder, F(0))
            before_j = uniformized(q, after, t, j-1)[0].get(founder, F(0)) if j else 0
            exact += (mass - before_i.get(state, 0)) * (through_j - before_j)
    assert omega1 > 0 and exact == h


if __name__ == '__main__':
    cases = check_two_sites()
    check_boundary_bridge()
    print(f'Checked {cases} rational two-site marginal comparisons and a two-slice founder bridge.')
