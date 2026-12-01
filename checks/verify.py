"""Independent finite checks of the orbit formula and its evaluator."""

from functools import cache
from itertools import combinations, permutations, product
from math import factorial
from count import newton_coefficients, orbit_count, sackin_minimizers


def matrix_coefficient(k, r):
    pairs = list(combinations(range(k), 2))
    triples = list(combinations(range(k), 3))
    permuted = [[pairs.index(tuple(sorted((p[i], p[j])))) for i, j in pairs]
                for p in permutations(range(k))]
    total = 0
    for values in product(range(r), repeat=len(pairs)):
        if len(set(values)) != r:
            continue
        entry = dict(zip(pairs, values))
        for a, b, c in triples:
            x, y, z = sorted((entry[a, b], entry[a, c], entry[b, c]))
            if not x == y < z:
                break
        else:
            total += sum(all(values[i] == values[j] for i, j in enumerate(p))
                         for p in permuted)
    value, remainder = divmod(total, factorial(k))
    assert remainder == 0
    return value


@cache
def shapes(n):
    # Parenthesized canonical strings, sorted at every binary node.
    if n == 1:
        return {"x": 0}
    out = {}
    for m in range(1, n // 2 + 1):
        for x, sx in shapes(m).items():
            for y, sy in shapes(n - m).items():
                out["(" + "".join(sorted((x, y))) + ")"] = sx + sy + n
    return out


@cache
def fischer(n):
    if n == 1:
        return 1
    h = (n - 1).bit_length()
    lower = (2 ** h + 3) // 4
    upper = 2 ** (h - 1)
    count = 0
    for m in range(lower, n // 2 + 1):
        other = n - m
        if other <= upper:
            x = fischer(m)
            count += x * (x + 1) // 2 if m == other else x * fischer(other)
    return count


if __name__ == "__main__":
    for k in range(1, 5):
        assert newton_coefficients(k) == [matrix_coefficient(k, r) for r in range(k)]
    for n in range(1, 17):
        scores = shapes(n)
        best = min(scores.values())
        assert sum(s == best for s in scores.values()) == sackin_minimizers(n)
    for n in range(1, 257):
        assert fischer(n) == sackin_minimizers(n), n
    for h in range(2, 13):
        for k in range(13):
            if k <= 2**h:
                assert orbit_count(h, k) == fischer(2**h + k)
    assert newton_coefficients(3) == [0, 0, 1]
    assert newton_coefficients(4) == [0, 0, 1, 2]
    assert sackin_minimizers(2**1000 + 3) == 1000 * 999 // 2
    print("Burnside matrices k=1..4; all shapes n=1..16; Fischer n=1..256;")
    print("fixed offsets k<=12 at heights 2..12; and n=2^1000+3 passed.")
