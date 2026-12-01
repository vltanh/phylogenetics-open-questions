"""Exhaust both objectives on short rows by independent column enumeration."""

from fractions import Fraction as F
from itertools import product
from random import Random
from trace import trace, score


def alignments(lengths):
    rows = [[] for _ in lengths]

    def go(t):
        if all(len(r) == n for r, n in zip(rows, lengths)):
            yield [tuple(r) for r in rows]
            return
        active = [i for i, n in enumerate(lengths) if len(rows[i]) < n]
        for mask in range(1, 1 << len(active)):
            used = [i for j, i in enumerate(active) if mask >> j & 1]
            for i in used:
                rows[i].append(t)
            yield from go(t + 1)
            for i in used:
                rows[i].pop()

    return list(go(0))


def run():
    rng = Random(1993)
    count = 0
    for lengths in ((1, 1, 2), (2, 2, 1), (2, 2, 2), (0, 1, 2), (3, 2, 1)):
        paths = alignments(lengths)
        all_edges = [
            (i, a, j, b)
            for i, n in enumerate(lengths)
            for j, m in enumerate(lengths[:i])
            for a, b in product(range(n), range(m))
        ]
        for _ in range(32):
            edges = [
                (*e, F(rng.randint(1, 5), rng.randint(1, 3)))
                for e in all_edges
                if rng.randrange(3)
            ]
            W = sum(e[-1] for e in edges)
            ans = trace(lengths, edges)
            best = max(score(p, edges) for p in paths)
            active = [
                sorted(
                    {a for i, a, j, b, w in edges if i == v}
                    | {b for i, a, j, b, w in edges if j == v}
                )
                for v in range(len(lengths))
            ]
            compact = alignments([len(row) for row in active])
            distortion = min(
                sum(
                    w * abs(p[i][active[i].index(a)] - p[j][active[j].index(b)])
                    for i, a, j, b, w in edges
                )
                for p in compact
            )
            assert ans["score"] == score(ans["columns"], edges)
            assert sum(edges[e][-1] for e in ans["selected"]) == ans["score"]
            assert distortion == ans["distortion"]
            assert (
                ans["expectation"]
                <= ans["score"]
                <= best
                <= ans["upper"]
                <= ans["pair_upper"]
                <= W
            )
            assert len(lengths) * ans["score"] >= 2 * ans["pair_upper"]
            assert all(all(x < y for x, y in zip(r, r[1:])) for r in ans["columns"])
            assert 4 * (max(lengths) - 1) * ans["score"] >= W
            count += 1
    assert trace([], [])["score"] == 0
    assert trace([1, 1], [(0, 0, 1, 0, 7)])["score"] == 7
    assert trace([8, 8], [(0, 0, 1, 7, 3), (0, 7, 1, 0, -3)])["score"] == 3
    repeated = [(0, 0, 1, 0, 2), (1, 0, 0, 0, 3), (1, 0, 0, 0, -1), (0, 0, 1, 0, 0)]
    assert trace([1, 1], iter(repeated))["selected"] == [0, 1]
    for k in range(1, 10):
        for d in range(14):
            assert sum(a + d == b for a, b in product(range(k), repeat=2)) == max(
                0, k - d
            )
    for p in alignments((2, 2, 2)):
        # Three row pairs choose independently one of the four possible matches.
        pairs = [(0, 1), (1, 2), (0, 2)]
        expected_sum = sum(
            sum(p[i][x // 2] == p[j][x % 2] for (i, j), x in zip(pairs, pattern))
            for pattern in product(range(4), repeat=3)
        )
        assert 2 * expected_sum <= 3 * 64
    print(
        f"{count} weighted exhaustive alignments verified for both optima, derandomization and upper certificates."
    )


if __name__ == "__main__":
    run()
