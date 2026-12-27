"""Compare with a scalar dynamic program allowing all gap lengths."""
from itertools import product
from random import Random

from packed import pack, score, script
from stream import trace


def slow(A, B, w, g, h):
    d = {(0, 0): 0}
    for i in range(len(A) + 1):
        for j in range(len(B) + 1):
            if i or j:
                values = [d[i-k, j] + g + h*k for k in range(1, i+1)]
                values.extend(d[i, j-k] + g + h*k for k in range(1, j+1))
                if i and j:
                    values.append(d[i-1, j-1] + w(A[i-1], B[j-1]))
                d[i, j] = min(values)
    return d[len(A), len(B)]


def replay(A, B, w, g, h, seq):
    i = j = value = last = 0
    for op in seq:
        if op:
            assert not last or (last > 0 > op)
            value += g + h*abs(op)
            i += max(0, -op)
            j += max(0, op)
        else:
            value += w(A[i], B[j])
            i += 1
            j += 1
        last = op
    assert (i, j) == (len(A), len(B))
    return value


def compare(A, B, w, g, h):
    args = A, B, w, g, h
    s = slow(*args)
    assert replay(*args, trace(*args)) == s
    return s


def unequal(a, b):
    return 2 * int(a != b)


def binary(A, B, widths):
    s = compare(A, B, unequal, 1, 0)
    for width in widths:
        data = pack(A, width), pack(B, width), width
        assert score(*data) == s
        assert replay(A, B, unequal, 1, 0, script(*data)) == s


if __name__ == "__main__":
    words = [x for n in range(6) for x in product(range(2), repeat=n)]
    for A, B in product(words, repeat=2):
        binary(A, B, range(1, 7))
        for g, h in [(0, 0), (0, 2), (2, 0), (3, 1)]:
            compare(A, B, lambda a, b: 0 if a == b else 1 + 10*a, g, h)
        expected = 0 if len(A) == len(B) else 1 + abs(len(A) - len(B))
        assert compare(A, B, lambda a, b: 0, 1, 1) == expected
    rng = Random(841)
    for _ in range(80):
        A = rng.choices(range(2), k=rng.randrange(70))
        k = rng.randrange(len(A)+1)
        B = A[:k] + [0, 0, 1] + A[k:]
        binary(A, B, [1, 3, 4, 7, 16, 32, 64])
        rng.shuffle(A)
        binary(B, A, [1, 3, 4, 7, 16, 32, 64])
    for A, B in [("a" + "b"*8192, "a"), ("b"*8192 + "a", "a")]:
        for x, y in [(A, B), (B, A)]:
            args = x, y, unequal, 2, 1
            assert replay(*args, trace(*args)) == 8194
    print("Script replay and independent gap optimization agree.")
