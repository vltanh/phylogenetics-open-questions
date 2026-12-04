"""Independent enumeration, native-score phase transition, and clone compression."""
from itertools import combinations
from random import Random

from solver import merge, rank_single_windows

GAP = None


def literal_score(columns):
    score_table = {(x, y): (0 if x == y == GAP else 2 if x == y else
                            -2 if GAP in (x, y) else -1)
                   for x in (GAP, "A", "B") for y in (GAP, "A", "B")}
    return sum(score_table[x, y] for c in columns for x, y in combinations(c, 2))


def exact_words(rows):
    return tuple(tuple(x for x in row if x is not GAP) for row in rows)


def brute_columns(words):
    def generate(rem):
        if not any(rem):
            yield ()
            return
        ready = frozenset(i for i, row in enumerate(rem) if row)
        for k in range(1, len(ready) + 1):
            for active in combinations(ready, k):
                c = tuple(row[0] if i in active else GAP for i, row in enumerate(rem))
                next_rem = tuple(row[1:] if i in active else row for i, row in enumerate(rem))
                for tail in generate(next_rem):
                    yield (c,) + tail

    yield from generate(words)


def accepts(reference, windows, candidate):
    ref = tuple(zip(*reference))
    out = [c for c in candidate if any(x is not GAP for x in c)]
    stops = dict(windows)
    i = j = 0
    while i < len(ref):
        if i in stops:
            end = stops[i]
            words = exact_words(tuple(tuple(row[i:end]) for row in reference))
            needed = sum(map(len, words))
            first = j
            while j < len(out) and needed > 0:
                needed -= sum(x is not GAP for x in out[j])
                j += 1
            if needed or exact_words(tuple(tuple(col[q] for col in out[first:j])
                                           for q in range(len(reference)))) != words:
                return False
            i = end
        else:
            if j >= len(out) or out[j] != ref[i]:
                return False
            i, j = i + 1, j + 1
    return j == len(out)


def brute_optimum(G, H, WG, WH):
    n = len(G)
    words = exact_words(G + H)
    return max(literal_score(A) for A in brute_columns(words)
               if accepts(G, WG, [c[:n] for c in A]) and
               accepts(H, WH, [c[n:] for c in A]))


def small_optimizations():
    cases = [
        ((("A",), ("B",)), (("A", "B"),), ((0, 1),), ()),
        ((("A",), ("A",)), (("A",),), ((0, 1),), ((0, 1),)),
        ((("A", None, "B"), (None, "B", None)), (("B", "A"),), ((0, 2),), ()),
        ((("A", None), ("A", "B")), (("A", None), (None, "B")), ((0, 1),), ((0, 2),)),
        (((), ()), (("A",),), (), ()),
        ((("A",),), ((), ()), ((0, 1),), ()),
    ]
    rng = Random(9181)
    for _ in range(12):
        while True:
            group = tuple(tuple(rng.choice((GAP, "A", "B")) for _ in range(2))
                          for _ in range(2))
            if all(any(x is not GAP for x in c) for c in zip(*group)):
                break
        other = (tuple(rng.choice(("A", "B")) for _ in range(2)),)
        cases.append((group, other, rng.choice(((), ((0, 1),), ((1, 2),), ((0, 2),))),
                      rng.choice(((), ((0, 2),)))))
    for G, H, WG, WH in cases:
        expected = brute_optimum(G, H, WG, WH)
        for compress in (False, True):
            actual, value, _ = merge(G, H, WG, WH, compress=compress)
            assert exact_words(actual) == exact_words(G + H)
            assert literal_score(zip(*actual)) == value == expected
            assert accepts(G, WG, tuple(zip(*actual[:len(G)])))
            assert accepts(H, WH, tuple(zip(*actual[len(G):])))
    print(f"{len(cases)} independent exhaustive restricted optima checked, with and without compression")


def window_ranking():
    cases = (
        ((("A", None, "A"), ("B", "A", "B")), (("A", "B"), ("B", None))),
        ((("A", "B", "A"), (None, "A", "A")), (("B", "A", "B"),)),
        ((("A",), ("B",)), (("A", "B"),) * 2),
        ((("A", "B"), (None, "B")), ((), ())),
    )
    bounds_tested = 0
    for G, H in cases:
        candidates = tuple(combinations(range(len(G[0]) + 1), 2))
        baseline, ranking = rank_single_windows(G, H, candidates)
        assert baseline == brute_optimum(G, H, (), ())
        for window, score in ranking.items():
            assert score == brute_optimum(G, H, (window,), ())
            bounds_tested += 1
    print(f"{bounds_tested} single-window ranking scores checked against exhaustive alignments")


def witness_family():
    cases = ((1, 1), (1, 2), (2, 1), (2, 2), (2, 4), (3, 7), (8, 16), (100, 200))
    for r, t in cases:
        X = (("A",),) * r + (("B",),) * r
        Y = (("A", "B"),) * t
        base = 2 * r * (r - 1) + 2 * t * (t - 1) - 4 * r * r
        frozen, sf, states_f = merge(X, Y)
        opened, so, states_o = merge(X, Y, ((0, 1),))
        assert states_f == (2, 3) and states_o == (4, 3)
        assert sf == base + 3 * r * (r - t)
        assert so == base + max(0, 3 * r * (r - t))
        assert literal_score(zip(*frozen)) == sf
        assert literal_score(zip(*opened)) == so
        assert exact_words(opened) == X + Y
    G, H = (("A",), ("B",)), (("A", "B"),) * 2
    assert brute_optimum(G, H, ((0, 1),), ((0, 2),)) == 0
    assert brute_optimum(G, H, (), ()) == -3
    print(f"{len(cases)} phase-transition cases checked, including 400 rows and a 30,000-point repair")


if __name__ == "__main__":
    small_optimizations()
    window_ranking()
    witness_family()
