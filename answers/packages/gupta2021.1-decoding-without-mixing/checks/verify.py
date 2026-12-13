"""Exhaustive exact checks for small alignment graphs and the two-mode example."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb


@cache
def paths(lengths, prefix):
    """Generate all complete paths by choosing the nonempty set of rows to emit."""
    if prefix == lengths:
        return ((),)
    available = [i for i, (count, length) in enumerate(zip(prefix, lengths)) if count < length]
    result = []
    for flags in product((False, True), repeat=len(available)):
        rows = [i for i, use in zip(available, flags) if use]
        if rows:
            column = tuple((i, prefix[i]) for i in rows)
            successor = tuple(count + (i in rows) for i, count in enumerate(prefix))
            result.extend((column,) + tail for tail in paths(lengths, successor))
    return tuple(result)


@cache
def emitted(alignment, n):
    prefix = [0] * n
    result = set()
    for column in alignment:
        result.add((tuple(prefix), column))
        for i, j in column:
            assert j == prefix[i]
            prefix[i] += 1
    return result


@cache
def at(alignment):
    return {residue: column for column in alignment for residue in column}


@cache
def mismatch(a, b):
    return sum(column != at(b)[r] for r, column in at(a).items())


@cache
def homology(alignment):
    return {(x, y) for c in alignment for i, x in enumerate(c) for y in c[i+1:]}


def check_all_small_traces(lengths):
    candidates = paths(lengths, (0,) * len(lengths))
    count = missing_reference = 0
    for trace in combinations_with_replacement(candidates, 3):
        vertices = set.union(*(emitted(A, len(lengths)) for A in trace))
        allowed = [A for A in candidates if emitted(A, len(lengths)) <= vertices]
        assert all(A in allowed for A in trace)
        freq = Counter(c for A in trace for c in A)
        score = lambda A: sum(len(c) * freq[c] for c in A)
        modal = sum(max(freq[at(A)[r]] for A in trace) for r in at(trace[0]))
        top = max(map(score, allowed))
        for A in allowed:
            if score(A) != top:
                continue
            for B in candidates:
                distance = mismatch(A, B)
                risk = sum(mismatch(T, B) for T in trace)
                assert distance <= risk
                if B in allowed:
                    assert 3 * distance <= 2 * risk
                else:
                    missing_reference += 1
                for gamma in (Q(1, 6), Q(1, 3), Q(1, 2)):
                    unsupported = sum(Q(freq[c], 3) < Q(1, 2) + gamma for c in at(B).values())
                    assert distance <= unsupported + Q(modal - top, 3) / (2 * gamma)
                for a, b in ((A, B), (B, A)):
                    assert 2 * len(homology(a) - homology(b)) <= (len(lengths) - 1) * distance
                count += 1
    return count, missing_reference


def block_path(bits):
    return tuple(c for i, flag in enumerate(bits)
                 for c in ([((0, i), (1, i))] if flag else [((0, i),), ((1, i),)]))


def check_recombination():
    # Neither sample bank member with one miss matches all three blocks.
    trace = [block_path(bits) for bits in [(1, 1, 0), (1, 0, 1), (0, 1, 1)]]
    truth = block_path((1, 1, 1))
    assert truth not in trace
    available = set.union(*(emitted(a, 2) for a in trace))
    assert emitted(truth, 2) <= available
    freq = Counter(c for a in trace for c in a)
    score = lambda a: sum(len(c)*freq[c] for c in a)
    assert score(truth) > max(map(score, trace))
    for a in paths((3, 3), (0, 0)):
        if a != truth and emitted(a, 2) <= available:
            assert score(a) < score(truth)


def check_mode_law():
    delta = Q(1, 37)
    for m in range(1, 10):
        p_zero = Q(1)
        for _ in range(m):
            p_zero = p_zero * (1 - delta) + (1 - p_zero) * delta
        excess = p_zero - Q(1, 2)
        assert excess == (1 - 2 * delta)**m / 2
        for b in range(1, 11):
            d0 = [comb(b, k) * Q(9, 10)**k * Q(1, 10)**(b-k) for k in range(b+1)]
            d1 = [comb(b, k) * Q(3, 5)**k * Q(2, 5)**(b-k) for k in range(b+1)]
            tv = sum(abs(d-e) for d, e in zip(d0, d1)) / 2
            transient = [p_zero*d + (1-p_zero)*e for d, e in zip(d0, d1)]
            permanent = [(d+e)/2 for d, e in zip(d0, d1)]
            assert sum(abs(d-e) for d, e in zip(transient, permanent)) / 2 == excess * tv
            assert sum(d-e for k, (d, e) in enumerate(zip(d0, d1)) if 4*k >= 3*b) <= tv


def main():
    counts = [check_all_small_traces(lengths) for lengths in ((2, 2), (1, 1, 1))]
    check_recombination()
    check_mode_law()
    print(f"Verified {sum(x for x, _ in counts)} decoder/reference cases, "
          f"including {sum(y for _, y in counts)} missing-reference paths.")


if __name__ == '__main__':
    main()
