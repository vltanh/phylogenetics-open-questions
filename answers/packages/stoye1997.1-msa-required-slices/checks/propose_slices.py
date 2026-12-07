"""Generate all DCA-style cuts before invoking the sliced MSA executable."""

from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path


def fasta(path):
    words = []
    for line in path.read_text().splitlines():
        if line.startswith(">"):
            words.append("")
        elif line.strip():
            if not words:
                raise ValueError("FASTA starts with a row header")
            fragment = "".join(line.split()).upper()
            if not fragment.isascii() or not fragment.isalpha():
                raise ValueError("FASTA should contain only ungapped ASCII letters")
            words[-1] += fragment
    if len(words) < 2 or any(not word for word in words):
        raise ValueError("Supply at least two nonempty sequences")
    return tuple(words)


def prefix_dist(left, right, mismatch, gap):
    costs = [[i * gap] + [0] * len(right) for i in range(len(left) + 1)]
    costs[0] = [j * gap for j in range(len(right) + 1)]
    for i, a in enumerate(left, 1):
        for j, b in enumerate(right, 1):
            costs[i][j] = min(costs[i - 1][j] + gap, costs[i][j - 1] + gap,
                              costs[i - 1][j - 1] + mismatch * (a != b))
    return costs


def propose(words, limit, radius, mismatch, gap):
    pairs = list(combinations(range(len(words)), 2))

    def split(begin, finish):
        lengths = tuple(b - a for a, b in zip(begin, finish))
        if min(lengths) <= limit:
            return []
        fragments = [word[a:b] for word, a, b in zip(words, begin, finish)]
        pivot = max(range(len(words)), key=lengths.__getitem__)
        midpoint = lengths[pivot] // 2
        through = {}
        for i, j in pairs:
            left, right = fragments[i], fragments[j]
            front = prefix_dist(left, right, mismatch, gap)
            back = prefix_dist(left[::-1], right[::-1], mismatch, gap)
            # The discarded pair optimum is constant over the candidate cuts.
            through[i, j] = [
                [front[x][y] + back[len(left) - x][len(right) - y] for y in range(len(right) + 1)]
                for x in range(len(left) + 1)
            ]
        windows = []
        for row, length in enumerate(lengths):
            if row == pivot:
                windows.append((midpoint,))
                continue
            if row < pivot:
                center = min(range(length + 1), key=lambda x: through[row, pivot][x][midpoint])
            else:
                center = min(range(length + 1), key=lambda x: through[pivot, row][midpoint][x])
            windows.append(range(max(0, center - radius), min(length, center + radius) + 1))
        best = min(product(*windows), key=lambda x: sum(through[i, j][x[i]][x[j]] for i, j in pairs))
        cut = tuple(a + b for a, b in zip(begin, best))
        return [*split(begin, cut), cut, *split(cut, finish)]

    return split((0,) * len(words), tuple(map(len, words)))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("fasta", type=Path)
    parser.add_argument("--limit", type=int, default=8)
    parser.add_argument("--radius", type=int, default=1)
    parser.add_argument("--mismatch", type=int, default=2)
    parser.add_argument("--gap", type=int, default=1)
    args = parser.parse_args()
    if args.limit < 1 or min(args.radius, args.mismatch, args.gap) < 0:
        parser.error("Limit must be positive and the other parameters must be nonnegative")
    for site in propose(fasta(args.fasta), args.limit, args.radius, args.mismatch, args.gap):
        print(*site)
