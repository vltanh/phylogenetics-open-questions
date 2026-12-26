"""Exhaustive exact checks for small alignment graphs and the two-mode example."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, prod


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
    missing_reference = False
    for trace in combinations_with_replacement(candidates, 3):
        vertices = set.union(*(emitted(A, len(lengths)) for A in trace))
        allowed = [A for A in candidates if emitted(A, len(lengths)) <= vertices]
        assert all(A in allowed for A in trace)
        freq = Counter(c for A in trace for c in A)
        score = lambda A: sum(len(c) * freq[c] for c in A)
        modal = sum(max(freq[at(A)[r]] for A in trace) for r in at(trace[0]))
        top = max(map(score, allowed))
        sample_score = sum(score(A) for A in trace)
        assert sample_score <= 3 * top
        for A in candidates:
            for B in candidates:
                distance = mismatch(A, B)
                risk = sum(mismatch(T, B) for T in trace)
                assert 9 * distance <= 2 * (3 * risk + sample_score - 3 * score(A))
                if A in allowed and score(A) == top:
                    assert 3 * distance <= 2 * risk
                    missing_reference |= B not in allowed
                for gamma in (Q(1, 6), Q(1, 3), Q(1, 2)):
                    unsupported = sum(Q(freq[c], 3) < Q(1, 2) + gamma for c in at(B).values())
                    assert distance <= unsupported + Q(modal - score(A), 3) / (2 * gamma)
                for a, b in ((A, B), (B, A)):
                    local = sum(len(c) - 1 for r, c in at(a).items() if c != at(b)[r])
                    assert 2 * len(homology(a) - homology(b)) <= local
                    assert local <= (len(lengths) - 1) * distance
    assert missing_reference


def block_path(bits):
    return tuple(c for i, flag in enumerate(bits)
                 for c in ([((0, i), (1, i))] if flag else [((0, i),), ((1, i),)]))


def check_recombination():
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
            assert tv >= 1 - Q(187, 200)**b


def check_missing_tie():
    paired = block_path((True,))
    split = block_path((False,))
    truth = split[::-1]
    graph = emitted(paired, 2) | emitted(split, 2)
    assert not emitted(truth, 2) <= graph
    counts = Counter(paired + split)
    scores = {sum(len(c)*counts[c] for c in a) for a in paths((1, 1), (0, 0))
              if emitted(a, 2) <= graph}
    assert scores == {2}
    assert mismatch(paired, truth) == 2 and mismatch(split, truth) == 0


def check_unavailable_columns():
    pairs = tuple(((2*i, 0), (2*i+1, 0)) for i in range(3))
    singletons = tuple((r,) for c in pairs for r in c)
    trace = [singletons]
    for c in pairs:
        trace.append(((c[0],),) + tuple(k for k in pairs if k != c) + ((c[1],),))
    vertices = set.union(*(emitted(a, 6) for a in trace))
    initial = {c for prefix, c in vertices if not any(prefix)}
    assert initial and all(len(c) == 1 for c in initial)
    assert set(Counter(c for a in trace for c in a).values()) == {2}
    assert [mismatch(a, pairs) for a in trace] == [6, 2, 2, 2]


def match_probability(z):
    return Q(3, 5) if z else Q(9, 10)


def block_win(modes):
    """Sum exact point probabilities above half the sample size."""
    dist = [Q(1)]
    for z in modes:
        p = match_probability(z)
        dist = [(1-p)*a + p*b for a, b in zip(dist + [0], [0] + dist)]
    return sum(dist[len(modes)//2+1:])


def check_conditional():
    for m in range(1, 9):
        worst = sum(comb(m, k)*Q(3, 5)**k*Q(2, 5)**(m-k) for k in range(m//2+1, m+1))
        assert worst == block_win([True]*m)
        for modes in product((False, True), repeat=m):
            good = block_win(modes)
            assert good >= worst
            for r in (Q(60, 49), Q(2)):
                tilt = prod(p/r + (1-p)*r for p in map(match_probability, modes))
                assert 1-good <= tilt
                for b in (1, 3, 17):
                    assert good**b >= 1 - b*tilt
                    assert good**b >= 1 - b*Q(4801, 4900)**m


def check_exact_decoder():
    """Compare graph optima over full paths against the tail and product formula."""
    columns = tuple(product((False, True), repeat=2))
    candidates = paths((2, 2), (0, 0))
    truth = block_path((True, True))
    delta = Q(1, 37)
    for m in range(1, 5):
        successful = []
        for bits in product(columns, repeat=m):
            trace = tuple(map(block_path, bits))
            available = set.union(*(emitted(a, 2) for a in trace))
            freq = Counter(c for a in trace for c in a)
            scores = {a: sum(len(c)*freq[c] for c in a) for a in candidates
                      if emitted(a, 2) <= available}
            best = max(scores.values())
            success = scores.get(truth) == best and all(
                mismatch(a, truth) == 0 for a in scores if scores[a] == best)
            assert success == all(2*sum(block) > m for block in zip(*bits))
            if success:
                successful.append(bits)
        markov = Q(0)
        modes_mass = Q(0)
        for modes in product((False, True), repeat=m):
            probabilities = tuple(map(match_probability, modes))
            direct = sum(prod(p if hit else 1-p
                              for pair, p in zip(bits, probabilities) for hit in pair)
                         for bits in successful)
            assert direct == block_win(modes)**2
            weight = prod(1-delta if a == b else delta
                          for a, b in zip((False,) + modes, modes))
            modes_mass += weight
            markov += weight*direct
        assert modes_mass == 1 and block_win([True]*m)**2 <= markov <= 1


def check_scalar_diagnostic():
    for s in (1, 2, 3, 6, 7, 39, 45, 49, 50):
        n = 20*s
        z = [0]*(5*s) + [1]*(10*s) + [0]*(5*s)
        assert 2*sum(z) == n
        assert z != sorted(z) and z != sorted(z, reverse=True)
        cov = []
        for j in range(max(1+n//4, n-15)):
            value = Q(sum((2*a-1)*(2*b-1) for a, b in zip(z, z[j:])), 4*(n-j))
            assert value == Q(n-5*j, 4*(n-j))
            cov.append(value)
            if value < cov[0] / (100*n):
                assert value == 0 and j == 4*s and j > 3
                cov.pop()
                break
        assert len(cov) == 4*s
        time = 1 + 2*sum(cov[1:])/cov[0]
        assert 4*s < time < 5*s - Q(1, 4)
        assert int(n/time) == 4
        delta = Q(1, 37)
        weight = prod(1-delta if a == b else delta for a, b in zip([0] + z, z))
        assert weight == delta**2*(1-delta)**(n-2)
        if s == 6:
            failure_bound = 900*Q(143, 200)**60
            assert 1-block_win(z)**900 <= failure_bound < Q(1, 100000)
    assert 900*Q(4801, 4900)**900 < Q(1, 100000)


def main():
    for lengths in ((2, 2), (1, 1, 1)):
        check_all_small_traces(lengths)
    check_missing_tie()
    check_unavailable_columns()
    check_recombination()
    check_mode_law()
    check_conditional()
    check_exact_decoder()
    check_scalar_diagnostic()
    print("Path scores, pair incidences, sharpness, conditional decoding and scalar diagnostics pass.")


if __name__ == '__main__':
    main()
