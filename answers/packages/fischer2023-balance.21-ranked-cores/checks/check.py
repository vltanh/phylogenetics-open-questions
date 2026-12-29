"""Independent brute-force shape, branching-level and numerical checks."""
from functools import cache
from itertools import combinations_with_replacement
from math import comb


@cache
def shapes(n):
    if n == 1:
        return ((),)
    trees = []
    for a in range(1, n // 2 + 1):
        b = n - a
        if a == b:
            trees.extend(combinations_with_replacement(shapes(a), 2))
        else:
            trees.extend((u, v) for u in shapes(a) for v in shapes(b))
    return tuple(trees)


@cache
def stats(tree):
    if not tree:
        return 1, 0
    (a, c), (b, d) = map(stats, tree)
    return a + b, abs(a-b) + c + d


def direct_counts(limit):
    opt, count = [0, 0], [0, 1]
    for n in range(2, limit+1):
        terms = []
        for a in range(1, n//2+1):
            b = n-a
            score = opt[a] + opt[b] + b-a
            ways = (count[a] * count[b] if a != b else comb(count[a]+1, 2))
            terms.append((score, ways))
        best = min(t[0] for t in terms)
        opt.append(best)
        count.append(sum(w for c, w in terms if c == best))
    return opt, count


@cache
def digits(n):
    return sum(i.bit_count() for i in range(n))


@cache
def ranked(s, first, j):
    """All increasing admissible cores. Child order uses canonical Python tuples."""
    if s == 1:
        return ((),)
    out = set()
    for r in range(first, j):
        for a in range(1, s//2+1):
            b = s-a
            if digits(a)+digits(b)+a != digits(s):
                continue
            for u in ranked(a, r+1, j):
                for v in ranked(b, r+1, j):
                    out.add((r, *sorted((u, v))))
    return tuple(out)


def levels(tree):
    if not tree:
        return set()
    r, u, v = tree
    return {r} | levels(u) | levels(v)


def perfect_core_row(m, k):
    row = [1] * (k+1)
    for _ in range(m):
        total = 0
        for i, previous in enumerate(row):
            total += comb(previous+1, 2)
            row[i] = total
    return row


def check():
    opt, count = direct_counts(768)
    tested = 0
    for n in range(1, 17):
        scores = [stats(t)[1] for t in shapes(n)]
        assert min(scores) == opt[n] and scores.count(opt[n]) == count[n]
        tested += len(scores)
    print(f"{tested} unlabelled shapes through 16 leaves agree with direct optimization.")
    equations = 0
    for s in range(1, 9):
        coeffs = [sum(len(levels(t)) == j for t in ranked(s, 0, j)) for j in range(s)]
        for h in range(10):
            if s <= 2**h:
                assert sum(c*comb(h, j) for j,c in enumerate(coeffs)) == count[2**h+s]
                equations += 1
    print(f"{equations} positive-formula evaluations by enumerating ranked cores.")
    pairs = 0
    bound_checks = 0
    for m in range(10):
        row = perfect_core_row(m, 9)
        for k, value in enumerate(row):
            n = 2**m * (2**k + 1)
            if n < len(count):
                assert value == count[n]
                pairs += 1
            s = 2**m
            assert value <= (k+1)**(s-1)
            for t in range(1, min(m, k+1)+1):
                base = (k+1)//t
                assert base**(s-2**(m-t)) <= value*2**(s-1)
                bound_checks += 1
    print(f"{pairs} compressed counts match global optimization, {bound_checks} lower bounds checked.")
    assert count[6] == 2 and count[12] == 4
    assert all(count[4*n] >= 3 for n in range(3, 193) if n & (n-1))
    for n in range(1, 385):
        assert count[2*n] >= comb(count[n]+1, 2)
    print("Positive-ray seeds and equal-split bounds passed.")


if __name__ == "__main__":
    check()
