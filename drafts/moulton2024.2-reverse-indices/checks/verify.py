#!/usr/bin/env python3
"""Independent exact arithmetic checks for the reverse construction and source matrix."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
import random
from reverse import mass, uniform, reverse_row, affine_row, disintegrate, reverse_index


def inverse(matrix):
    n = len(matrix)
    rows = [list(map(Q, row)) + [Q(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        value = rows[j][j]
        rows[j] = [a / value for a in rows[j]]
        for i in range(n):
            if i != j:
                value = rows[i][j]
                rows[i] = [a - value*b for a, b in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def main():
    rng = random.Random(20261129)
    row_cases = 0
    signed_failures = 0
    for n in range(2, 9):
        for signed in [False, True]:
            for _ in range(40):
                raw = [rng.randint(-8 if signed else 0, 8) for _ in range(n)]
                if not signed and sum(raw) == 0:
                    raw[0] = 1
                if signed:
                    row = tuple(map(Q, raw[:-1] + [1-sum(raw[:-1])]))
                else:
                    row = tuple(Q(x, sum(raw)) for x in raw)
                mask = rng.randrange(1, (1 << n)-1)
                side = {x for x in range(n) if mask >> x & 1}
                other = set(range(n)) - side
                d = disintegrate(side, row)
                assert sum(d['left']) == sum(d['right']) == 1
                assert all(d['left'][x] == 0 for x in other)
                assert all(d['right'][x] == 0 for x in side)
                p = sum(row[x] for x in side)
                criterion = ((p != 0 or all(row[x] == 0 for x in side)) and
                             (p != 1 or all(row[x] == 0 for x in other)))
                assert d['exact'] == criterion
                if not signed:
                    assert d['exact'] and all(x >= 0 for x in d['left']+d['right'])
                if not criterion:
                    signed_failures += 1
                corrected = affine_row(side, row)
                assert sum(corrected) == 1
                for x in side:
                    assert corrected[x]/2 + (p-Q(1,2))/len(side) == row[x]
                # Recover arbitrary local rows from a weighted lift without using normalization.
                h = uniform(n, side)
                k = uniform(n, other)
                q = Q(rng.randint(1, 9), 10)
                g = tuple(q*a+(1-q)*b for a,b in zip(h,k))
                assert reverse_row(side,g) == h and reverse_row(other,g) == k
                row_cases += 1
    assert not disintegrate({0,1}, (Q(-1), Q(1), Q(1)))['exact']
    zero = disintegrate({0,1}, (Q(0),Q(0),Q(1)))
    assert zero['exact'] and zero['left_free'] and zero['left'] == (Q(1,2),Q(1,2),Q(0))
    assert affine_row({0,1}, (Q(1),Q(0),Q(0))) == (Q(3,2),Q(-1,2),Q(0))

    source_bases = source_rows = 0
    negative_rows = 0
    for n in range(3,8):
        pairs = list(combinations(range(n),2))
        circular = [set(range(a,b+1)) for a in range(n-1) for b in range(a,n-1)]
        systems = [circular]
        if n >= 5:
            omitted = {(0,1),(0,2),(1,2)} | {(0,i) for i in range(3,n)}
            systems.append([{i} for i in range(n)] + [set(e) for e in pairs if e not in omitted])
        for splits in systems:
            M = [[Q((a in A) != (b in A)) for a,b in pairs] for A in splits]
            R = inverse(M)
            p = len(pairs)
            assert all(sum(M[i][e]*R[e][j] for e in range(p)) == (i==j)
                       for i in range(p) for j in range(p))
            # Literal source double sum, independent of the reverse implementation.
            for i,A in enumerate(splits):
                g = tuple(sum((M[i][e]*R[e][j] for e,(a,b) in enumerate(pairs)
                               if x in (a,b) for j in range(p)), Q(0))/2 for x in range(n))
                assert sum(g) == 1 and sum(g[x] for x in A) == Q(1,2)
                d = disintegrate(A,g)
                assert d['exact'] and d['half_lift']
                assert d['left'] == tuple(2*g[x] if x in A else Q(0) for x in range(n))
                source_rows += 1
                negative_rows += any(x < 0 for x in g)
            source_bases += 1

    example = reverse_index(json.loads((Path(__file__).parent/'example.json').read_text()))
    assert [tuple(x['coefficients']) for x in example['cluster_rows']] == [
        (Q(1),Q(0),Q(0)),(Q(0),Q(1,2),Q(1,2)),(Q(1,3),Q(1,3),Q(1,3))]
    assert negative_rows > 0 and signed_failures > 0
    result = dict(status='passed', row_cases=row_cases, signed_singular_cases=signed_failures,
                  literal_source_bases=source_bases, literal_source_rows=source_rows,
                  signed_source_rows=negative_rows, lean_compiled=False)
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
