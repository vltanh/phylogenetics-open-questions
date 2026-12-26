"""Check padding, clause scores, and complete selector instances."""

import sys
from functools import cache
from itertools import product

from reduction import allocate, frame, grouped_cnf, payload, reduce_cover, select, tape


def lcs_length(words):
    """Match the next chosen letter at its earliest feasible index in each word."""
    alphabet = sorted(set.intersection(*(set(word) for word in words)))
    tables = []
    for word in words:
        table = [[-1] * len(alphabet)]
        for pos in range(len(word) - 1, -1, -1):
            row = table[-1].copy()
            if word[pos] in alphabet:
                row[alphabet.index(word[pos])] = pos + 1
            table.append(row)
        tables.append(table[::-1])

    @cache
    def solve(positions):
        best = 0
        for letter in range(len(alphabet)):
            ends = tuple(table[pos][letter] for table, pos in zip(tables, positions))
            if -1 not in ends:
                best = max(best, 1 + solve(ends))
        return best

    return solve((0,) * len(words))


def subseq(w, source):
    it = iter(source)
    return all(c in it for c in w)


def test_padding():
    for k in range(3, 8):
        a, v, L = frame(k)
        for i in range(k):
            assert a[i] * v[i] == L
            assert all(v[j] % a[i] == 0 for j in range(k) if i != j)
            batches = [(L - v[i] + b - 1) // b for b in a]
            assert sum(batches) == L - v[i] + 1
            for j in range(k):
                assert batches[j] * a[i] == (a[i] - 1) * v[j] + int(i == j)
    f = frame(3)
    a, v, _ = f
    for lengths in product(range(5), repeat=3):
        words = [tape(b, u) for b, u in zip(a, lengths)]
        assert lcs_length(words) <= sum(lengths)
    for extra in product(range(3), repeat=3):
        t = sum((b - 1) * x for b, x in zip(a, extra))
        u = allocate(f, t, extra)
        assert all(subseq(u, tape(a[i], t * v[i] + extra[i])) for i in range(3))


def test_scores():
    for k, d in [(3, 1), (3, 2), (4, 1), (4, 2)]:
        low = (k * d) ** 2 + d - 1
        for vectors in product(list(product((0, 1), repeat=d)), repeat=k):
            words = [payload(k, i, v) for i, v in enumerate(vectors)]
            covered = all(any(c) for c in zip(*vectors))
            assert lcs_length(words) == low + int(covered)
    # A crossing can score above every isolated tuple without paying for a split.
    rows = (("xf", "xf"), ("xx", "ff"), ("xfx", "xfx"))
    assert {lcs_length(words) for words in product(*rows)} == {1}
    assert lcs_length(["xf", "xxff", "xfx"]) == 2


def witness(rows, indices):
    k, n, d = len(rows), len(rows[0]), len(rows[0][0])
    chosen = [row[i] for row, i in zip(rows, indices, strict=True)]
    m = k * d
    low = m * m + d - 1
    D = m * m + m + low
    B = (k + 1) * D
    f = frame(k)
    a = f[0]
    T = 2 * n * D * sum(t - 1 for t in a[1:])
    offset = [0] + [n + j - indices[0] for j in indices[1:]]
    pre = allocate(f, T, [D * j for j in offset])
    post = allocate(f, T, [0] + [D * (2 * n - j) for j in offset[1:]])
    signal = ""
    for c in zip(*chosen):
        first = next(i for i, hit in enumerate(c) if hit)
        signal += "m" * (m * first) + "x" + "m" * (m * (k - first))
    assert len(signal) == low + 1
    window = "".join(
        "<" * B + (signal if j == indices[0] else "f" * low) + ">" * B for j in range(n)
    )
    result = pre + window + post
    words, cutoff = reduce_cover(rows)
    assert len(result) == cutoff + 1 and all(subseq(result, w) for w in words)
    assert len(set(map(len, words))) == 1
    assert all(set(w) <= set("01<>mxf#") for w in words)


def test_cnf():
    for n, clauses, expected in [
        (3, [[-1, 2], [3]], True),
        (3, [[1], [-1]], False),
        (3, [[]], False),
        (3, [[1, -2], [2, -3], [3, -1]], True),
        (5, [[-4, 2], [5, -5], [-1, 3]], True),
        (5, [[1, 4], [-4], [-1]], False),
    ]:
        rows = grouped_cnf(3, n, clauses)
        yes = False
        for pick in product(range(1 << ((n + 2) // 3)), repeat=3):
            assignment = [(pick[j % 3] >> (j // 3)) & 1 for j in range(n)]
            truth = all(
                any(assignment[abs(x) - 1] == (x > 0) for x in c) for c in clauses
            )
            cover = all(
                any(row[j][a] for row, j in zip(rows, pick))
                for a in range(len(clauses))
            )
            assert truth == cover
            if truth:
                yes = True
                witness(rows, pick)
        assert yes == expected


def oracle_cases():
    for rows in [
        (("x", "m"), ("x", "x"), ("m", "x")),
        (("x", "m"), ("x", "x"), ("m", "m")),
    ]:
        words, t = select(rows, 1, 0)
        assert t == 768
        print(*words)


if __name__ == "__main__":
    if sys.argv[1:] == ["--cases"]:
        oracle_cases()
    else:
        test_padding()
        test_scores()
        test_cnf()
        print("Binary tapes, payload scores and grouped clause witnesses verified.")
