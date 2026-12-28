"""Compare pair closure with exhaustive tests in the generating quartet table."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
from recover import deficit, lift, recover, synthesize


def exhaustive(n, rows, root):
    result = []
    for k in range(2, n - 1):
        for A in combinations([x for x in range(n) if x != root], k):
            for q, p in rows.items():
                i = set(q) & set(A)
                if len(i) == 2:
                    mates = i if q[0] in i else set(q) - i
                    if p[q.index(next(iter(mates - {q[0]}))) - 1] != 1:
                        break
            else:
                result.append(A)
    return sorted(result)


def check_recovery(D):
    assert recover(D) == [(2, 3, 4, 5)]
    assert deficit(D, {0, 1}) == 0 and deficit(D, {2, 4}) == 10
    assert recover(D, root=5) == [(0, 1)]
    rng = Random(753)
    for n in range(4, 8):
        qs = list(combinations(range(n), 4))
        p = (F(1, 3),) * 3
        rows = dict.fromkeys(qs, p)
        U = synthesize(n, rows)
        if n > 4:
            assert lift(U) != rows
        assert not recover(U)
        tree = dict.fromkeys(qs, (1, 0, 0))
        assert recover(synthesize(n, tree)) == sorted(tuple(range(i, n)) for i in range(2, n - 1))
        for k in (0, 2, n // 2, n - 2):
            # Plant a genuine split when k is nonzero.
            side = set(rng.sample(range(n), k))
            data = {}
            for q in qs:
                inside = side.intersection(q)
                if len(inside) == 2:
                    data[q] = tuple(int((q[0] in inside) == (v in inside)) for v in q[1:])
                else:
                    values = rng.choice([(1, 0, 0), (1, 1, 0), (1, 3, 2)])
                    data[q] = tuple(F(v, sum(values)) for v in rng.sample(values, 3))
            M = synthesize(n, data)
            lifted = lift(M)
            assert synthesize(n, lifted) == M
            for root in range(n):
                target = exhaustive(n, data, root)
                assert target == recover(M, root, lifted) == recover(M, root, data)
    for value in (0, 100, 9):
        bad = [row[:] for row in D]
        bad[0][1] = bad[1][0] = value
        try:
            recover(bad)
        except ValueError:
            continue
        raise AssertionError('infeasible matrix accepted')
