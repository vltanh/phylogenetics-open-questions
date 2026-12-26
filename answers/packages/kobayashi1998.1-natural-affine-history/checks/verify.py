"""Compare A* with exhaustive full alignments and direct pairwise projections."""
from itertools import combinations, product

from align import align


def witnesses(left):
    if not any(left):
        yield ()
        return
    for mask in range(1, 1 << len(left)):
        child = tuple(n - ((mask >> i) & 1) for i, n in enumerate(left))
        if min(child) < 0:
            continue
        for tail in witnesses(child):
            yield (mask,) + tail


def direct_score(words, witness, opening, extension, mismatch):
    letters = list(map(iter, words))
    columns = [tuple(next(it) if m & (1 << i) else None for i, it in enumerate(letters))
               for m in witness]
    assert all(list(it) == [] for it in letters)
    total = 0
    for i, j in combinations(range(len(words)), 2):
        last_gap = 0
        for col in columns:
            a, b = col[i], col[j]
            if a is None and b is None:
                continue
            if a is not None and b is not None:
                last_gap = 0
                total += (a != b) * mismatch
            else:
                direction = 1 if a is None else -1
                total += extension + (last_gap != direction) * opening
                last_gap = direction
    return total


def check(words, costs):
    o, e, m = costs
    actual, witness = align(words, opening=o, extension=e, mismatch=m)
    independent = min(direct_score(words, p, o, e, m) for p in witnesses(tuple(map(len, words))))
    assert actual == independent == direct_score(words, witness, o, e, m), (words, costs)


if __name__ == "__main__":
    pool = ["", "a", "b", "aa", "ab", "ba", "bb"]
    count = 0
    for words in product(pool, repeat=3):
        for costs in [(3, 1, 2), (1, 0, 5), (0, 2, 3)]:
            check(words, costs)
            count += 1
    for words in [(), ("",), ("abba",), ("ab", "a", "b", "ab")]:
        check(words, (3, 1, 2))
        count += 1
    print(f"{count} A* optima and witnesses agree with exhaustive direct projection.")
