"""Exhaustive constrained quartet scoring on a small JC69 scaffold."""
from itertools import combinations
from math import isclose
from statistics import mean

import numpy as np

import simulate

K = 6
N = 3*K + 3
TRIPLES = [(i, i+1, i+2) for i in range(3, N, 3)]


def bit(x):
    return 1 << int(x)


def mask(t):
    return sum(map(bit, t))


def trees():
    """Test every candidate split subset of size N−3, with taxon zero as anchor."""
    family = [mask(range(2, N))]
    family.extend(mask(range(2, a)) for a, _, _ in TRIPLES[1:])
    for a, b, c in TRIPLES:
        family.extend((mask((a, b, c)), mask((a, b)), mask((a, c))))
    assert len(set(family)) == N-3+K
    conflict = [(u, v) for u, v in combinations(family, 2) if u & v and u & ~v and v & ~u]
    for candidate in combinations(family, N-3):
        parts = set(candidate)
        if not any(u in parts and v in parts for u, v in conflict):
            yield parts


def supports(rep):
    rng = np.random.default_rng([1545, K, rep])
    guided, local = [], []
    for i, t in enumerate(TRIPLES):
        others = [j for j in range(1, N) if j not in t]
        chosen = rng.choice(others, 4, replace=False)
        guided.extend(t + (int(x),) for x in [0, *chosen])
        near = sorted(set(range(K)) - {i}, key=lambda j: (abs(i-j), j))
        local.extend(t + (TRIPLES[j][0],) for j in near[:5])
    sample = set()
    while len(sample) < 5*K:
        sample.add(frozenset(map(int, rng.choice(N, 4, replace=False))))
    uniform = []
    for q in sample:
        t = next((t for t in TRIPLES if set(t) < q), ())
        uniform.append(t + tuple(sorted(q.difference(t))))
    return {'guided1': guided[::5], 'guided5': guided, 'local1': local[::5],
            'local5': local, 'uniform5': uniform}


def distances(data, q):
    """Build each flattening directly, then use its squared singular values."""
    letters = data[list(q)].astype(np.int64)
    for partner in (1, 2, 3):
        i, j = sorted({1, 2, 3} - {partner})
        m = np.zeros((16, 16))
        np.add.at(m, (4*letters[0]+letters[partner], 4*letters[i]+letters[j]), 1)
        m /= data.shape[1]
        eig = np.linalg.eigvalsh(m @ m.T)
        yield np.sqrt(np.maximum(eig[:6], 0).sum())


def displayed(tree, q):
    labels = set()
    for edge in tree:
        side = [bool(bit(x) & edge) for x in q]
        if sum(side) == 2:
            labels.add(side[1:].index(side[0]))
    label, = labels
    return label


def exhaustive(candidates, design, observed, truth):
    score = [sum(displayed(tree, q) == observed[q] for q in design) for tree in candidates]
    best = max(score)
    winners = [t for t, s in zip(candidates, score, strict=True) if s == best]
    states = [[mask((a, c)) in t for t in winners] for a, _, c in TRIPLES]
    ties = [len(set(s)) > 1 for s in states]
    errors = [mean(v != int(b) for v in s) for s, b in zip(states, truth, strict=True)]
    return mean(errors), mean(ties)


def population():
    """Explicit JC69 state sums for local and distant witnesses."""
    def transition(length):
        contrast = np.exp(-4*length/3)
        return contrast*np.eye(4) + (1-contrast)/4

    for tip in (.295, .355, .21, .21+.015*332):
        lengths = (.12, .12, .16, tip)
        p = np.einsum('ij,ia,ib,jc,jd->abcd', transition(.04)/4,
                      *(transition(u) for u in lengths))
        assert isclose(p.sum(), 1)
        low = np.sqrt(6)*(1-np.exp(-4*.04/3))*np.exp(-4*sum(lengths)/3)/16
        high = np.sqrt(3)*np.exp(-4*tip/3)/2
        for partner in (1, 2, 3):
            m = p.swapaxes(1, partner).reshape(16, 16)
            score = np.linalg.norm(np.linalg.svd(m, compute_uv=False)[10:])
            if partner == 1:
                assert score < 1e-13
            else:
                assert low <= score <= high


def check():
    population()
    candidates = list(trees())
    assert len(candidates) == 2**K
    lengths = (1024, 8192)
    for rep in (0, 5):
        truth, data = simulate.generate(K, max(lengths), np.random.default_rng([1544, K, rep]))
        table = dict(simulate.evaluate(K, rep, lengths))
        designs = supports(rep)
        queries = sorted(set().union(*designs.values()))
        for size in lengths:
            seq = data[:, :size]
            observed = {}
            for q, batch in zip(queries, simulate.scores(seq, queries), strict=True):
                v = list(distances(seq, q))
                np.testing.assert_allclose(batch, v, rtol=1e-9, atol=1e-11)
                observed[q] = next(i for i, z in enumerate(v) if z <= min(v)+1e-12)
            for name, qs in designs.items():
                exact = exhaustive(candidates, qs, observed, truth)
                reported = table[size, name]
                assert all(isclose(u, v, abs_tol=1e-13) for u, v in zip(exact, reported, strict=True))
    print('Flattening and exhaustive MQSST checks passed.')


if __name__ == '__main__':
    check()
