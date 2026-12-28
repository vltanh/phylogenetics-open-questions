"""Exact natural-affine sum-of-pairs A* for short tuples of strings."""
from functools import cache
from heapq import heappop, heappush
from itertools import combinations


def align(words, *, opening=3, extension=1, mismatch=2):
    """Return the minimum cost and a witness as one bit mask per column.

    Each projected run of r single gaps costs opening + r * extension.
    All double gaps disappear in each projection. A matching pair is free.
    """
    if min(opening, extension, mismatch) < 0:
        raise ValueError("costs must be nonnegative")
    words = tuple(words)
    ends = tuple(map(len, words))
    k = len(words)
    pairs = list(combinations(range(k), 2))

    @cache
    def pair(i, j, x, y, last):
        # last = +1 for i alone, -1 for j alone, 0 for a tie.
        if (x, y) == (ends[i], ends[j]):
            return 0
        candidates = []
        if x < ends[i]:
            candidates.append(extension + (last != 1) * opening + pair(i, j, x + 1, y, 1))
        if y < ends[j]:
            candidates.append(extension + (last != -1) * opening + pair(i, j, x, y + 1, -1))
        if x < ends[i] and y < ends[j]:
            candidates.append(mismatch * (words[i][x] != words[j][y])
                              + pair(i, j, x + 1, y + 1, 0))
        return min(candidates)

    def estimate(pos, ages):
        return sum(pair(i, j, pos[i], pos[j], (ages[j] > ages[i]) - (ages[j] < ages[i]))
                   for i, j in pairs)

    start = ((0,) * k, (0,) * k)
    distance = {start: 0}
    parent = {}
    queue = [(estimate(*start), 0, start)]
    while queue:
        _, cost, state = heappop(queue)
        if cost != distance[state]:
            continue
        pos, ages = state
        if pos == ends:
            witness = []
            while state in parent:
                state, mask = parent[state]
                witness.append(mask)
            return cost, list(reversed(witness))
        available = sum(1 << i for i in range(k) if pos[i] < ends[i])
        mask = available
        while mask:
            moving = tuple(bool(mask & (1 << i)) for i in range(k))
            step = 0
            for i, j in pairs:
                if moving[i] and moving[j]:
                    step += mismatch * (words[i][pos[i]] != words[j][pos[j]])
                elif moving[i]:
                    step += extension + opening * (ages[j] <= ages[i])
                elif moving[j]:
                    step += extension + opening * (ages[i] <= ages[j])
            new_pos = tuple(x + moved for x, moved in zip(pos, moving))
            raw = tuple(0 if moved else a + 1 for a, moved in zip(ages, moving))
            rank = {a: r for r, a in enumerate(sorted(set(raw)))}
            new_ages = tuple(rank[a] for a in raw)
            child = new_pos, new_ages
            new_cost = cost + step
            if child not in distance or new_cost < distance[child]:
                distance[child] = new_cost
                parent[child] = state, mask
                heappush(queue, (new_cost + estimate(*child), new_cost, child))
            mask = (mask - 1) & available
    raise AssertionError("every tuple of finite strings has an alignment")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("words", nargs="+")
    parser.add_argument("--opening", type=int, default=3)
    parser.add_argument("--extension", type=int, default=1)
    parser.add_argument("--mismatch", type=int, default=2)
    args = parser.parse_args()
    optimal, masks = align(args.words, opening=args.opening, extension=args.extension,
                           mismatch=args.mismatch)
    print("Minimum cost", optimal)
    for i, word in enumerate(args.words):
        letters = iter(word)
        print("".join(next(letters) if mask & (1 << i) else "-" for mask in masks))
