"""Check exact nested contact dynamic programming against full alignment enumeration."""

from functools import cache
from itertools import product
from random import Random

M, X, Y = range(3)
PREVIOUS = (M, X)
MOVES = ((1, 1), (1, 0), (0, 1))
IMPOSSIBLE = float("-inf")


@cache
def structures(i, k):
    if i == k:
        return ((),)
    cases = list(structures(i + 1, k))
    for j in range(i + 1, k):
        for inside, following in product(structures(i + 1, j), structures(j + 1, k)):
            cases.append(((i, j),) + inside + following)
    return tuple(cases)


@cache
def alignments(m, n):
    if m == n == 0:
        return ((),)
    return tuple((move,) + suffix for move, (di, dj) in enumerate(MOVES)
                 if di <= m and dj <= n for suffix in alignments(m - di, n - dj))


def full_score(alignment, q, reward, transition, terminal):
    i = j = 0
    prev = M
    total = 0
    matched = {}
    for move in alignment:
        if move == M:
            matched[i] = j + 1
            total += q[i][j]
        total += transition[prev][move]
        di, dj = MOVES[move]
        i += di
        j += dj
        prev = move
    for (a, b), score in reward.items():
        if a in matched and b in matched:
            total += score[matched[a], matched[b]]
    return total + terminal[prev]


def optimal(m, n, q, reward, transition, terminal):
    windows = tuple((x, y) for x in range(n + 1) for y in range(x, n + 1))
    identity = {(x, y, e, f): 0 if x == y and e == f else IMPOSSIBLE
                for x, y in windows for e, f in product(PREVIOUS, repeat=2)}

    y_runs = {(e, 0): (0, e) for e in PREVIOUS}
    for e in PREVIOUS:
        for r in range(1, n + 1):
            score, last = y_runs[e, r - 1]
            y_runs[e, r] = score + transition[last][Y], Y

    def unit(i):
        table = {}
        for (x, y), e, f in product(windows, PREVIOUS, PREVIOUS):
            r = y - x - (f == M)
            score = IMPOSSIBLE
            if r >= 0:
                score, last = y_runs[e, r]
                score += transition[last][f]
                if f == M:
                    score += q[i][y - 1]
            table[x, y, e, f] = score
        return table

    def compose(left, right, pair=None):
        result = {}
        for (x, y), e, f in product(windows, PREVIOUS, PREVIOUS):
            best = IMPOSSIBLE
            for p, g in product(range(x, y + 1), PREVIOUS):
                a, b = left[x, p, e, g], right[p, y, g, f]
                if a == IMPOSSIBLE or b == IMPOSSIBLE:
                    continue
                extra = pair[p, y] if pair is not None and g == f == M else 0
                best = max(best, a + b + extra)
            result[x, y, e, f] = best
        return result

    mate = {a: b for a, b in reward}

    def build(i, k):
        if i == k:
            return identity
        if i not in mate:
            here, end = unit(i), i + 1
        else:
            j = mate[i]
            inner_right = compose(build(i + 1, j), unit(j))
            here = compose(unit(i), inner_right, reward[i, j])
            end = j + 1
        return here if end == k else compose(here, build(end, k))

    table = build(0, m)
    candidates = []
    for j, last in product(range(n + 1), PREVIOUS):
        trailing, end = y_runs[last, n - j]
        candidates.append(table[0, j, M, last] + trailing + terminal[end])
    return max(candidates)


def star_merge(pairs, m):
    nrows = len(pairs)
    columns = []
    for i in range(m + 1):
        for row, (_, runs) in enumerate(pairs):
            for letter in runs[i]:
                columns.append((None,) + tuple(letter if j == row else None
                                                for j in range(nrows)))
        if i < m:
            columns.append((i,) + tuple(matched[i] for matched, _ in pairs))
    return columns


def run():
    rng = Random(2801)
    comparisons = 0
    for m, n in product(range(6), repeat=2):
        for contacts in structures(0, m):
            for mode in range(3):
                q = [[rng.randrange(-4, 5) for _ in range(n)] for _ in range(m)]
                terminal = tuple(rng.randrange(-3, 4) for _ in range(3))
                transition = [[rng.randrange(-5, 4) for _ in range(3)] for _ in range(3)]
                if mode == 1:
                    transition[X][Y] = transition[Y][X] = IMPOSSIBLE
                if mode == 2:
                    transition[Y][Y] = IMPOSSIBLE
                rewards = {edge: {(a, b): rng.randrange(-6, 9)
                                  for a in range(1, n + 1) for b in range(a + 1, n + 1)}
                           for edge in contacts}
                expected = max(full_score(word, q, rewards, transition, terminal)
                               for word in alignments(m, n))
                obtained = optimal(m, n, q, rewards, transition, terminal)
                assert expected == obtained, (m, n, contacts, mode, expected, obtained)
                comparisons += 1
    for _ in range(300):
        m = rng.randrange(9)
        rows = []
        for _ in range(rng.randrange(2, 8)):
            matched = [None if rng.randrange(3) else rng.randrange(10) for _ in range(m)]
            insertions = [tuple(rng.randrange(10) for _ in range(rng.randrange(4)))
                          for _ in range(m + 1)]
            rows.append((matched, insertions))
        merged = star_merge(rows, m)
        for row, (aligned, insertion) in enumerate(rows, start=1):
            observed = [(c[0], c[row]) for c in merged if c[0] is not None or c[row] is not None]
            expected = [(None, x) for x in insertion[0]]
            for i, value in enumerate(aligned):
                expected.append((i, value))
                expected.extend((None, x) for x in insertion[i + 1])
            assert observed == expected
    print(f"{comparisons} exact optimal-score checks; 300 star projection checks")


if __name__ == "__main__":
    run()
