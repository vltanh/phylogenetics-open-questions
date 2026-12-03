"""Independent numeric representations and exhaustive score cuts."""

from fractions import Fraction as F
from itertools import combinations, pairwise
from math import lcm, prod
from random import Random

from parametric import (aligned_factors, best_at, cells, compare_form, dot,
                        exact_nj, score_line_supports, summary_set)


def multiplicative_nj(n, bases):
    active = list(range(n))
    matrix = dict(zip(combinations(active, 2), bases))
    masks = {i: 1 << i for i in active}
    full = (1 << n) - 1
    splits, history = [], []

    def get(a, b):
        return 1 if a == b else matrix[tuple(sorted((a, b)))]

    for new in range(n, 2 * n - 3):
        m = len(active)
        row = {a: prod(get(a, b) for b in active) for a in active}
        a, b = min(combinations(active, 2),
                   key=lambda pair: (get(*pair) ** (m - 2) / (row[pair[0]] * row[pair[1]]), pair))
        history.append((a, b))
        active.remove(a)
        active.remove(b)
        d = {(i, j): get(i, j) ** 2 for i, j in combinations(active, 2)}
        for i in active:
            d[i, new] = get(i, a) * get(i, b) / get(a, b)
        matrix = d
        active.append(new)
        masks[new] = masks[a] | masks[b]
        splits.append(min(masks[new], full ^ masks[new]))
    return tuple(sorted(splits)), tuple(history)


def check_comparisons(rng):
    comparisons = 0
    for _ in range(365):
        size = rng.randrange(2, 10)
        bases = [F(rng.randrange(1, 100), rng.randrange(1, 100)) for _ in range(size)]
        exponent = {j:F(rng.randint(-20, 20), rng.randrange(1, 6)) for j in range(size)}
        scale = lcm(*(value.denominator for value in exponent.values()))
        product = prod(base ** int(scale * exponent[i]) for i, base in enumerate(bases))
        assert compare_form(bases, exponent) == (product > 1) - (product < 1)
        comparisons += 1
    huge = 1 << 1500
    assert compare_form([F(huge + 1), F(2)], {0:F(1), 1:F(-1500)}) == 1
    assert compare_form([F(huge - 1), F(2)], {0:F(1), 1:F(-1500)}) == -1
    exp = 1 << 300
    assert compare_form([F(6), F(10), F(15), F(30)],
                        {0:F(exp), 1:F(exp), 2:F(exp), 3:F(-2 * exp)}) == 0
    return comparisons + 3


def check_nj(rng):
    count = 0
    for n in range(3, 9):
        for _ in range(23):
            bases = [F(rng.randint(20, 40), rng.randint(7, 19))
                     for _ in combinations(range(n), 2)]
            assert exact_nj(n, bases) == multiplicative_nj(n, bases)
            count += 1
        equal = [F(8, 3)] * (n * (n - 1) // 2)
        assert exact_nj(n, equal) == multiplicative_nj(n, equal)
        count += 1
    return count


def test_envelopes(rng):
    checks = reductions = 0
    for _ in range(140):
        vectors = {tuple(rng.randrange(8) for _ in range(6)) for _ in range(rng.randint(4, 28))}
        c = tuple(F(rng.randint(-8, 8), 3) for _ in range(6))
        u = tuple(F(rng.randint(-6, 6), 2) for _ in range(6))
        left, right = F(-4), F(4)
        known = set(score_line_supports(vectors, c, u))
        known = {left, right} | {x for x in known if left < x < right}
        cuts = {left, right}
        for a, b in combinations(vectors, 2):
            slope = dot(a, u) - dot(b, u)
            if slope:
                x = (dot(b, c) - dot(a, c)) / slope
                if left < x < right:
                    cuts.add(x)
        def visit(s):
            ordered = sorted(s)
            return s | {(a + b) / 2 for a, b in pairwise(ordered)}
        left_side = {best_at(vectors, c, u, x) for x in visit(known)}
        right_side = {best_at(vectors, c, u, x) for x in visit(cuts)}
        assert left_side == right_side and known <= cuts
        checks += len(visit(cuts))
        reductions += len(cuts) - len(known)
    return checks, reductions


def verify_fixtures():
    c, u = (2, -3, -2, -3, -2, -1), (0, 0, 1, 0, 0, 0)
    sequences = ("AGTTTCA", "ATTCTTA", "ATTTGTA", "ATTTTTA")
    supports = [summary_set(a, b) for a, b in combinations(sequences, 2)]
    outputs = list(cells(4, supports, c, u, F(-4), F(1), "K80"))
    assert [(v["start"], v["end"], v.get("splits")) for v in outputs] == [
        ("-4", "-4", (5,)), ("-4", "-1", (3,)), ("-1", "-1", (5,)), ("-1", "1", (3,)),
        ("1", "1", (5,)),
    ]
    sequences = ("TGACGTT", "TCACTGT", "TCGTGGT", "GCACGGT")
    supports = [summary_set(a, b) for a, b in combinations(sequences, 2)]
    result = []
    for model in ("JC", "K80", "K81"):
        bases = [aligned_factors(best_at(s, c, u, F(-2)), model) for s in supports]
        result.append(exact_nj(4, bases)[0])
    assert result == [(5,), (5,), (6,)]
    saturated = list(cells(3, [{(0,1,0,0,0,0)}] * 3, c, u, F(0), F(0), "K81"))
    assert len(saturated[0]["undefined"]) == 3
    print("K80 boundary −1 gives 02|13, both neighboring open cells give 01|23")
    print("Second quartet: JC and K80 give 02|13, K81 gives 03|12")


if __name__ == "__main__":
    seed = Random(8423)
    comparisons = check_comparisons(seed)
    nj = check_nj(seed)
    tests, removed = test_envelopes(seed)
    verify_fixtures()
    print(f"{comparisons} exact product comparisons; {nj} fully independent NJ runs")
    print(f"{tests:,} rational score witnesses; {removed:,} nonexposed cuts discarded")
