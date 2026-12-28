"""Compare sparse dual recovery with dense primal enumeration and exact KKT fits."""

from fractions import Fraction as Q
from itertools import product
from random import Random
from blocks import fit, gram
from weighting import inverse_transpose_product, pairs, split_product, transpose_product
from verify import exact_nnls, literal_C, run


def check(n, d, w, truth):
    answer = fit(n, d, w)
    assert answer["weights"] == truth
    assert answer["gap"] == 0
    assert all(truth[i] > 0 for i in answer["positive"])
    assert all(truth[i] == 0 for i in answer["zero"])
    residual = [x-y for x, y in zip(split_product(n, truth), d)]
    assert transpose_product(n, residual) == answer["gradient"]
    assert sum(t*t for t in residual)/2 == answer["objective"]
    return answer


def example(n, zero, forced, perturb):
    ids = pairs(n)
    z = [Q(0) if p in zero else Q(3 + (p[0] + p[1]) % 4, 2) for p in ids]
    s = [Q(1) if p in forced else Q(0) for p in ids]
    d = [a-b for a, b in zip(split_product(n, z), inverse_transpose_product(n, s))]
    w = z.copy()
    w[0] += perturb
    return check(n, d, w, z)


def main():
    rng = Random(20261227)
    for n in range(2, 10):
        h, ids, c = gram(n), pairs(n), literal_C(n)
        b = [[Q(c[i][p]*c[j][q] - c[i][q]*c[j][p], 2) for p, q in ids] for i, j in ids]
        for i, row in enumerate(h):
            assert len(row) <= 9
            for j in range(len(ids)):
                assert row.get(j, 0) == sum(x*y for x, y in zip(b[i], b[j]))
    for n in (2, 3, 4):
        m = len(pairs(n))
        cases = list(product([-1, 0, 2], repeat=m)) if n < 4 else list(product([0, 1], repeat=m))
        for _ in range(16):
            cases.append([Q(rng.randrange(-6, 15), rng.randrange(1, 8)) for _ in range(m)])
        for d in cases:
            z = exact_nnls(n, d)
            for w in (None, [0]*m, z, [Q(rng.randrange(9), 7) for _ in range(m)]):
                check(n, d, w, z)
    for n in (10, 31, 64):
        forced = {(1, 4), (5, 8)}
        zero = forced | {(2, 4), (2, 5)}
        a = example(n, zero, forced, Q(1, 10**11))
        assert a["proposal_gap"] > 0 and sorted(a["blocks"]) == [(1, 0), (3, 2)]
        assert example(n, set(), set(), 0)["blocks"] == []
    loose = example(64, zero, forced, Q(1, 10**7))
    assert sorted(loose["blocks"]) == [(1, 1), (3, 3)]
    assert fit(2, [0], [1])["positive"] == set()
    for args in ((1, []), (3, [2]), (2, [2], [-1])):
        try:
            fit(*args)
        except ValueError:
            continue
        raise AssertionError(args)
    print("Exact dual blocks agree with dense primal optima and constructed KKT fits.")


if __name__ == "__main__":
    run()
    main()
