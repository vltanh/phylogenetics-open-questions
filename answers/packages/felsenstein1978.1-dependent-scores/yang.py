"""Floating-point support comparisons for Yang (1996), Tree 3A."""
from itertools import product
from pathlib import Path
import json

import numpy as np
from scipy.linalg import expm
from scipy.special import gammainc, gammaincinv


def rates(shape):
    if shape is None:
        return [1.0]
    cuts = gammaincinv(shape, [.25, .5, .75])
    means = 4*np.diff([0, *gammainc(shape+1, cuts), 1])
    assert np.all(means > 0) and abs(sum(means)-4) < 1e-12
    return means


def supports(kappa, shape, freq):
    # T, C, A, G. The generator is normalized to a stationary mean rate of one.
    indices = range(4)
    Q = np.array([[0.0 if i == j else freq[j]*(kappa if i//2 == j//2 else 1)
                   for j in indices] for i in indices])
    Q -= np.diag(Q.sum(axis=1))
    Q /= -(Q.diagonal() @ freq)
    votes = np.zeros(3)
    grid = rates(shape)
    for rate in grid:
        mid, a, b, c, d = [expm(Q*rate*t) for t in (0.1, 0.1, 0.5, 0.2, 1)]
        joint = np.einsum("i,ij,it,iu,jv,jw->tuvw", freq, mid, a, b, c, d)
        assert abs(joint.sum()-1) < 1e-11 and joint.min() >= 0
        for x, y in product(indices, repeat=2):
            if x != y:
                votes += np.array([joint[x, x, y, y], joint[x, y, x, y],
                                   joint[x, y, y, x]])/len(grid)
    return votes


def comparisons():
    out = []
    for model, freq in [('K80', [.25]*4), ('HKY85', [.1, .2, .3, .4])]:
        for kappa, alpha in product((1, 5, 20), (None, .8, .2)):
            a, b, c = supports(kappa, alpha, freq)
            assert b > a and b > c
            out.append([model, kappa, alpha, *map(float, (a, b, c))])
    return out


if __name__ == '__main__':
    expected = json.loads(Path(__file__).with_name('yang.json').read_text())
    for a, b in zip(comparisons(), expected, strict=True):
        assert a[:3] == b[:3] and max(abs(x-y) for x, y in zip(a[3:], b[3:])) < 1e-11
    print('The long-pendant split wins throughout the Tree 3A grid.')
