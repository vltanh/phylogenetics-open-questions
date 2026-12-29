"""Check voltage rows and box corners against quartet sums."""
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

from classify_uniform import resistance_matrix
from weighted import assignments, orders, solve, voltage_rows


def direct(matrix, order):
    return all(max(matrix[i][j] + matrix[k][l], matrix[i][l] + matrix[j][k])
               <= matrix[i][k] + matrix[j][l]
               for i, j, k, l in combinations(order, 4))


def check(matrices):
    n = len(matrices[0])
    rows = set().union(*(voltage_rows(m) for m in matrices))
    generated = list(orders(n, rows))
    expected = [(0,) + tail for tail in permutations(range(1, n))
                if all(direct(m, (0,) + tail) for m in matrices)]
    assert generated == expected
    return set(generated)


def table(n, entries):
    m = [[0] * n for _ in range(n)]
    for (i, j), v in zip(combinations(range(n), 2), entries, strict=True):
        m[i][j] = m[j][i] = v
    return m


def main():
    assert list(orders(0, [])) == [()]
    for n in range(1, 6):
        for entries in product(range(2), repeat=n * (n - 1) // 2):
            check([table(n, entries)])
    rng = Random(771)
    for n in range(4, 8):
        for _ in range(15):
            a = table(n, [rng.randrange(-3, 6) for _ in combinations(range(n), 2)])
            b = table(n, [rng.randrange(5) for _ in combinations(range(n), 2)])
            assert check([a, b]) == check([a]) & check([b])
    edges = list(combinations(range(4), 2))
    for w in product((1, 3), repeat=len(edges)):
        check([resistance_matrix(4, edges, w)])
    for n in (4, 5):
        pairs = list(combinations(range(n), 2))
        for _ in range(14):
            rng.shuffle(pairs)
            bounds = [(1, 4) if i < 3 else (2, 2) for i in range(len(pairs))]
            data = {"n": n, "edges": pairs, "terminals": list(range(n)), "box": bounds}
            M = [resistance_matrix(n, pairs, w) for w in assignments(data, len(pairs))]
            valid = check(M)
            assert solve(data)["order"] == (list(min(valid)) if valid else None)
            for w in product((1, Fraction(5, 2), 4), repeat=3):
                m = resistance_matrix(n, pairs, w + (2,) * (len(pairs) - 3))
                assert valid <= check([m])
    for n in (5, 6):
        terminals = list(reversed(range(n)))
        edges = [(i, (i + 1) % n) for i in range(n)]
        result = solve({"n": n, "terminals": terminals, "edges": edges, "box": [(1, 3)] * n})
        assert result["order"] == terminals
    nodes = range(6)
    bipartite = list(product(range(3), range(3, 6)))
    assert not check([resistance_matrix(6, bipartite, [1] * len(bipartite))])
    assert solve({"n": 6, "edges": bipartite, "terminals": list(nodes),
                  "weights": [[1] * len(bipartite)]})["order"] is None
    for invalid in ({"weights": [[0]]}, {"weights": [[]]}, {"box": [[3, 1]]}):
        try:
            solve(dict(n=2, edges=[(0, 1)], terminals=[0, 1], **invalid))
        except ValueError:
            continue
        raise AssertionError(invalid)
    print("Exact matrix, voltage, common-order and box checks passed.")


if __name__ == "__main__":
    main()
