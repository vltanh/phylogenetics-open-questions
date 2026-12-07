"""Exact ordered-pair counts for uniform-alphabet LCS upper tails."""
from collections import Counter, deque
from fractions import Fraction
from itertools import product


def canonical(left, right):
    ids = {}
    def rename(word):
        return tuple(ids.setdefault(a, len(ids)) for a in word)
    return rename(left), rename(right)


def step(state, a, b, d):
    """Append one column. Arm offset h indexes cells (t,t-h) and (t-h,t)."""
    x, y, row, col = state
    inf = 2*d + 1
    width = min(d, len(x) + 1)

    def new_arm(old, other_history, letter):
        new = [inf] * (width + 2)
        for h in range(width, 0, -1):
            if h > len(other_history):  # the second prefix is empty
                new[h] = h
                continue
            diag = old[h] if other_history[-h] == letter else inf
            new[h] = min(inf, diag, 1 + old[h-1], 1 + new[h+1])
        return new

    top = new_arm(row, y, a)
    left = new_arm(col, x, b)
    diag = min(inf, row[0] if a == b else inf, 1 + top[1], 1 + left[1])
    if diag > 2*d:
        return None
    top[0] = left[0] = diag
    xnew, ynew = canonical((x + (a,))[-d:] if d else (), (y + (b,))[-d:] if d else ())
    return xnew, ynew, tuple(top[:-1]), tuple(left[:-1])


def weighted_columns(t, q):
    """Extension types for histories using t symbols, with their orbit sizes."""
    for a, b in product(range(t), repeat=2):
        yield a, b, 1
    if q > t:
        for a in range(t):
            yield a, t, q-t
            yield t, a, q-t
        yield t, t, q-t
    if q > t+1:
        yield t, t+1, (q-t)*(q-t-1)


START = (), (), (0,), (0,)


def transfer(q, d):
    if q < 1 or d < 0:
        raise ValueError("positive alphabet size and nonnegative deficit required")
    queue = deque([START])
    index = {START: 0}
    rows = []
    while queue:
        state = queue.popleft()
        t = len(set(state[0] + state[1]))
        counts = Counter()
        for a, b, weight in weighted_columns(t, q):
            destination = step(state, a, b, d)
            if destination is None:
                continue
            if destination not in index:
                index[destination] = len(index)
                queue.append(destination)
            counts[index[destination]] += weight
        rows.append(tuple(counts.items()))
    return rows


def advance(rows, counts):
    next_counts = [0]*len(rows)
    for count, edges in zip(counts, rows):
        if count:
            for j, weight in edges:
                next_counts[j] += count * weight
    return next_counts


def tail_counts(rows, n):
    counts = [1] + [0]*(len(rows)-1)
    yield 1
    for _ in range(n):
        counts = advance(rows, counts)
        yield sum(counts)


def p_value(n, q, score):
    if n < 0 or q < 1:
        raise ValueError("nonnegative length and positive alphabet size required")
    if score > n:
        return Fraction(0)
    if score <= 0:
        return Fraction(1)
    d = n-score
    if d == 2:
        from radius_two import fast_count
        count = fast_count(q, n)
    else:
        for count in tail_counts(transfer(q, d), n):
            pass
    return Fraction(count, q**(2*n))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int)
    parser.add_argument("alphabet", type=int)
    parser.add_argument("score", type=int)
    args = parser.parse_args()
    print(p_value(args.length, args.alphabet, args.score))
