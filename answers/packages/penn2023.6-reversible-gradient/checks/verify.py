#!/usr/bin/env python3
"""Exact, independent forward differentials and operation-count checks."""
from fractions import Fraction as Q
from math import comb
from random import Random
import json

from reversible_gradme import Counts, expected_weights, value_gradient
from reversible_gradme import normalized_row_gradient, softmax_row_gradient


def dense_direction(rows, directions, costs, rooted):
    """Dense forward-mode differentiation, independent of inverse/adjoints."""
    n = len(rows) + 2
    E = [[Q(0) for _ in range(n)] for _ in range(n)]
    H = [[Q(0) for _ in range(n)] for _ in range(n)]
    E[0][1] = E[1][0] = Q(1, 4 if rooted else 2)
    for k, (w, h) in enumerate(zip(rows, directions), 2):
        F = [[Q(0) for _ in range(n)] for _ in range(n)]
        J = [[Q(0) for _ in range(n)] for _ in range(n)]
        for i in range(k):
            for j in range(k):
                if i != j:
                    a = 1 - (w[i] + w[j]) / 2
                    da = -(h[i] + h[j]) / 2
                    F[i][j] = a * E[i][j]
                    J[i][j] = da * E[i][j] + a * H[i][j]
            F[i][k] = F[k][i] = w[i]/4 + sum(w[j]*E[i][j] for j in range(k))/2
            J[i][k] = J[k][i] = h[i]/4 + sum(h[j]*E[i][j] + w[j]*H[i][j]
                                                       for j in range(k))/2
        E, H = F, J
    return (sum(costs[i][j]*E[i][j] for i in range(n) for j in range(n)),
            sum(costs[i][j]*H[i][j] for i in range(n) for j in range(n)))


def main():
    rng = Random(20261129)
    cases = entries = direction_checks = 0
    for n in range(2, 13):
        for mode in range(5):
            rows = []
            for k in range(2, n):
                raw = ([int(i == mode % k) for i in range(k)] if mode < 2
                       else [rng.randrange(0, 8) for _ in range(k)])
                if not any(raw):
                    raw[0] = 1
                rows.append([Q(x, sum(raw)) for x in raw])
            costs = [[Q(rng.randrange(-8, 18), 7) for _ in range(n)] for _ in range(n)]
            for rooted in (False, True):
                counts = Counts()
                value, gradient = value_gradient(rows, costs, rooted, counts=counts)
                assert counts.forward_pairs == comb(n, 3)
                assert counts.reverse_pairs == comb(n, 3)
                assert counts.row_entries == comb(n, 2) - 1
                assert counts.peak_pair_cells == n*(n-1)
                for _ in range(3):
                    directions = [[Q(rng.randrange(-7, 8), 5) for _ in row] for row in rows]
                    f2, derivative = dense_direction(rows, directions, costs, rooted)
                    assert f2 == value
                    assert derivative == sum(g*h for gr, dr in zip(gradient, directions)
                                                  for g, h in zip(gr, dr))
                    direction_checks += 1
                # The unit directions verify actual ambient partial derivatives.
                if n <= 6 and mode == 2:
                    for t, row in enumerate(rows):
                        for r in range(len(row)):
                            h = [[Q(0) for _ in w] for w in rows]
                            h[t][r] = Q(1)
                            assert dense_direction(rows, h, costs, rooted)[1] == gradient[t][r]
                            entries += 1
                # Source-symmetry preservation and recovery, at every intermediate stage.
                all_states = [expected_weights(rows[:t], rooted) for t in range(len(rows)+1)]
                E = [row[:] for row in all_states[-1]]
                for k in range(n-1, 1, -1):
                    w = rows[k-2]
                    for j in range(1, k):
                        for i in range(j):
                            a = 1 - (w[i]+w[j])/2
                            assert Q(1, 2) <= a <= 1
                            E[j][i] /= a
                    E.pop()
                    assert E == all_states[k-2]
                cases += 1
    invalid = [[[Q(-1), Q(2)]], [[Q(1, 3), Q(1, 3)]], [[1]],
               [[float('nan'), 1.0]], [[float('inf'), 0.0]]]
    for rows in invalid:
        try:
            expected_weights(rows)
        except ValueError:
            pass
        else:
            raise AssertionError('Invalid weights accepted')
    normalizations = 0
    for k in range(2, 20):
        raw = [Q(rng.randrange(0, 8)) for _ in range(k)]
        if not any(raw):
            raw[0] = Q(1)
        mass = sum(raw)
        w = [x/mass for x in raw]
        g = [Q(rng.randrange(-8, 9), 7) for _ in raw]
        h = [Q(rng.randrange(-5, 6), 3) for _ in raw]
        dw = [(d*mass-x*sum(h))/mass**2 for x, d in zip(raw,h)]
        ng = normalized_row_gradient(raw,g)
        assert sum(x*y for x,y in zip(g,dw)) == sum(x*y for x,y in zip(ng,h))
        sg = softmax_row_gradient(w,g)
        assert sum(sg) == 0
        normalizations += 1
    receipt = {'cases': cases, 'arbitrary_direction_checks': direction_checks,
               'unit_partial_checks': entries, 'normalization_checks': normalizations,
               'invalid_inputs': len(invalid), 'arithmetic': 'exact rational',
               'operation_counts': 'both pair sweeps = binomial(n,3) for every case'}
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
