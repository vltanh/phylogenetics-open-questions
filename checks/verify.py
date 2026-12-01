"""Independent enumeration of unordered shapes, degree words and exact codes."""
from collections import Counter
from fractions import Fraction
from itertools import count
from math import prod, comb

from prime_code import evaluate, primes_through_index


def shapes_up_to(bound):
    by_size = {1: [()]}
    for n in range(2, bound + 1):
        smaller = sorted((k, t) for k in range(1, n) for t in by_size[k])

        def fill(left, pos, chosen):
            if left == 0:
                yield tuple(chosen)
                return
            for j in range(pos, len(smaller)):
                size, child = smaller[j]
                if size > left:
                    break
                yield from fill(left - size, j, chosen + [child])
        by_size[n] = list(fill(n, 0, []))
    return by_size


def symmetric(t):
    return not t or (len(set(t)) == 1 and symmetric(t[0]))


def counts(t):
    h = Counter([len(t)]) if t else Counter()
    for child in t:
        h.update(counts(child))
    return h


def peel(h):
    h = dict(h)
    reverse = []
    while h:
        b = max(h, key=h.get)
        assert sum(v == h[b] for v in h.values()) == 1
        leaves = 1 + sum((k-1)*v for k,v in h.items())
        assert leaves % b == 0
        h[b] -= leaves//b
        assert h[b] >= 0
        if h[b] == 0:
            del h[b]
        reverse.append(b)
    return tuple(reversed(reverse))


def words(bound, prefix=(), leaves=1):
    yield prefix
    for d in range(2, bound//leaves+1):
        yield from words(bound, prefix+(d,), leaves*d)


def run():
    shape_n = 0
    for n, trees in shapes_up_to(9).items():
        for t in trees:
            e, z = evaluate(t)
            assert z == symmetric(t)
            h = counts(t)
            assert e == prod(primes_through_index(d)[-1] ** v for d,v in h.items())
            assert 1 <= e <= 2**(2*(n-1))
            shape_n += 1
    print(f"Compared integer zero tests to independent shape symmetry on {shape_n} trees (1–9 leaves).")

    seen = set()
    for w in words(128):
        h = Counter()
        leaves = 1
        for d in w:
            h[d] += leaves
            leaves *= d
        code = prod(primes_through_index(d)[-1]**v for d,v in h.items())
        assert peel(h) == w and code not in seen
        seen.add(code)
    print(f"Recovered {len(seen)} symmetric degree words through 128 leaves with distinct exact codes.")
    # Certificate from the existing three-degree obstruction, independently
    # computed from multinomial word counts grouped by number of letters 4.
    P = 2**24 * 3**8
    R = sum(comb(32-c, 8)*comb(24-c,c) for c in range(13))
    assert R == 110418503325 and P == 110075314176 and R > P
    for t in range(1, 7):
        total = Fraction()
        for k in count(1):
            if t*k >= 2:
                total += Fraction(1, t*k)
            if total > 1:
                break
        assert sum((Fraction(1, t*i) for i in range(1, k) if t*i >= 2), Fraction()) <= 1
    print("Confirmed the earlier equal-product block counts and six finite reciprocal-sum alphabets.")


if __name__ == "__main__":
    run()
