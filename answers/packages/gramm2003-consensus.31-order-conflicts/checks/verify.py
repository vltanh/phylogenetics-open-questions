from itertools import combinations, permutations, product, pairwise
import random

from opsm import column_instance, matching_solve, row_instance, solve


def brute(matrix, k, s):
    n = len(matrix)
    m = len(matrix[0])
    return any(sum(all(row[x] < row[y] for x, y in pairwise(cols))
                   for row in matrix) >= k for cols in permutations(range(m), s)) if s <= m else False


def check(matrix, k, s, expected):
    ans = solve(matrix, k, s)
    assert (ans is not None) == expected, (matrix, k, s, expected)
    supported, other = matching_solve(matrix, k, s)
    if supported:
        assert (other is not None) == expected
    for candidate in [ans, other]:
        if candidate is None:
            continue
        rows, cols = candidate
        assert len(rows) == len(set(rows)) == k and len(cols) == len(set(cols)) == s
        assert all(matrix[i][x] < matrix[i][y] for i in rows for x, y in pairwise(cols))


def matrices():
    rng = random.Random(27)
    for n, m, alphabet in [(2, 3, 3), (3, 3, 2), (2, 4, 2)]:
        for data in product(range(alphabet), repeat=n*m):
            yield [data[i*m:(i+1)*m] for i in range(n)]
    for _ in range(100):
        yield [[rng.randrange(5) for _ in range(5)] for _ in range(5)]


def main():
    checks = 0
    for matrix in matrices():
        for k in range(1, len(matrix)+1):
            for s in range(1, len(matrix[0])+1):
                check(matrix, k, s, brute(matrix, k, s))
                checks += 1
    print("decision comparisons against permutation enumeration:", checks, flush=True)
    graph_checks = 0
    for v in range(2, 5):
        all_edges = tuple(combinations(range(v), 2))
        for selected in product([False, True], repeat=len(all_edges)):
            edges = tuple(e for e, take in zip(all_edges, selected) if take)
            for t in range(2, v+1):
                yes = any(all(e in edges for e in combinations(subset, 2))
                          for subset in combinations(range(v), t))
                for transform in (row_instance, column_instance):
                    check(*transform(v, edges, t), yes)
                    graph_checks += 1
    rng = random.Random(156)
    cover_checks = 0
    for _ in range(40):
        n, pairs = 6, 6
        matrix = []
        for i in range(n):
            row = []
            for p in range(pairs):
                base = 3*p
                u, v = rng.choice([(0, 1), (1, 0), (0, 0)])
                row.extend([base+u, base+v])
            matrix.append(row)
        for k in range(1, n+1):
            best = 0
            for rows in combinations(range(n), k):
                lens = {}
                for j in sorted(range(2*pairs), key=matrix[rows[0]].__getitem__):
                    lens[j] = 1 + max((value for i, value in lens.items()
                                      if all(matrix[z][i] < matrix[z][j] for z in rows)),
                                     default=0)
                best = max(best, max(lens.values()))
            for s in range(1, 2*pairs+1):
                supported, witness = matching_solve(matrix, k, s)
                assert supported and (witness is not None) == (s <= best)
                cover_checks += 1
    print("matching decisions on six-row, twelve-column matrices versus longest chains:", cover_checks)
    print("Clique reduction comparisons on all graphs with 2–4 vertices:", graph_checks)


if __name__ == "__main__":
    main()
