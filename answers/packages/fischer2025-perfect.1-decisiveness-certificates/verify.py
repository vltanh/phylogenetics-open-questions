"""Exact quartet-implication closure and independent checks for the paper.

Taxa are labelled 0,...,n-1. A quartet is a sorted tuple of four distinct taxa.
Running this module checks the separating families and the labelled six-taxon census.
The library entry points are covered_quartets, local_closure, and is_decisive.
"""

from collections import Counter
from itertools import combinations, product
from math import comb


def covered_quartets(loci):
    """Expand a collection of taxon subsets into its covered four-sets."""
    return {quartet for locus in loci for quartet in combinations(sorted(set(locus)), 4)}


def partitions(vertices):
    """Generate every unordered partition into four nonempty blocks once."""
    def extend(index, blocks):
        if index == len(vertices):
            if len(blocks) == 4:
                yield tuple(tuple(block) for block in blocks)
            return
        if len(blocks) + len(vertices) - index < 4:
            return
        vertex = vertices[index]
        for block in blocks:
            block.append(vertex)
            yield from extend(index + 1, blocks)
            block.pop()
        if len(blocks) < 4:
            blocks.append([vertex])
            yield from extend(index + 1, blocks)
            blocks.pop()

    yield from extend(0, [])


class PartitionTable:
    """Represent local transversals by bit masks over the global ordered quartets."""

    def __init__(self, n, width):
        if n < 0 or width < 4:
            raise ValueError("the number of taxa must be nonnegative and width at least four")
        self.n = n
        self.quartets = tuple(combinations(range(n), 4))
        self.bit = {quartet: 1 << i for i, quartet in enumerate(self.quartets)}
        self.full = (1 << len(self.quartets)) - 1
        self.windows = []
        for window in combinations(range(n), min(n, width)):
            quartets = self.encode(combinations(window, 4))
            cuts = tuple(self.encode(tuple(sorted(pick)) for pick in product(*blocks))
                         for blocks in partitions(window))
            self.windows.append((quartets, cuts))

    def encode(self, quartets):
        mask = 0
        for quartet in quartets:
            mask |= self.bit[quartet]
        return mask

    def close(self, mask):
        """Synchronous passes. An unhit partition protects each of its transversals."""
        while True:
            next_mask = mask
            for quartets, cuts in self.windows:
                if mask & quartets == quartets:
                    continue
                possible = 0
                for transversals in cuts:
                    if mask & transversals == 0:
                        possible |= transversals
                next_mask |= quartets & ~possible
            if next_mask == mask:
                return mask
            mask = next_mask


def local_closure(n, covered, width):
    table = PartitionTable(n, width)
    mask = table.close(table.encode(covered))
    return {quartet for quartet in table.quartets if mask & table.bit[quartet]}


def is_decisive(n, covered):
    """Directly try every four-way partition of the whole taxon set."""
    return all(any(tuple(sorted(choice)) in covered for choice in product(*blocks))
               for blocks in partitions(tuple(range(n))))


def anchored_closure(n, covered, width):
    """Independent reference algorithm using labelled colors and one quartet at a time."""
    covered = set(covered)
    vertices = set(range(n))
    all_quartets = set(combinations(range(n), 4))
    while True:
        before = len(covered)
        for target in sorted(all_quartets - covered):
            for extra in combinations(sorted(vertices - set(target)), min(width, n) - 4):
                window = set(target + extra)
                edges = [edge for edge in covered if set(edge) <= window]
                for labels in product(range(4), repeat=len(extra)):
                    color = dict(zip(target + extra, tuple(range(4)) + labels))
                    if all(len({color[x] for x in edge}) < 4 for edge in edges):
                        break
                else:
                    covered.add(target)
                    break
        if len(covered) == before:
            return covered


def parse(text):
    return {tuple(map(int, word)) for word in text.split()}


SEVEN = parse("0125 0136 0145 0156 0234 0246 0256 0345 0356 "
              "1234 1235 1256 1346 1456 2356 2456")
EIGHT = parse("0123 0127 0145 0146 0157 0234 0235 0236 0237 0256 0267 0345 "
              "0457 0467 1234 1246 1247 1257 1347 1356 1367 1456 1467 2357 "
              "2367 2456 3467 3567")


def pentagon():
    cycle = {frozenset((i, (i + 1) % 5)) for i in range(5)}
    return {q for q in combinations(range(6), 4) if frozenset(set(range(6)) - set(q)) not in cycle}


def blowup(n, covered, vertex=0):
    """Duplicate vertex using n as its new copy."""
    result = set()
    for q in combinations(range(n + 1), 4):
        projection = tuple(sorted(vertex if x == n else x for x in q))
        if len(set(projection)) < 4 or projection in covered:
            result.add(q)
    return result


def census_six():
    five = PartitionTable(6, 5)
    exact = PartitionTable(6, 6)
    cuts = exact.windows[0][1]
    counts = Counter()
    for mask in range(five.full + 1):
        complete = five.close(mask) == five.full
        decisive = all(mask & transversals for transversals in cuts)
        assert not complete or decisive
        counts[mask.bit_count(), complete, decisive] += 1
    print("Six-taxon census (edges: FTT, decisive, decisive outside FTT)")
    for k in range(16):
        ftt = counts[k, True, True]
        extra = counts[k, False, True]
        if ftt + extra:
            print(f"{k}: {ftt}, {ftt + extra}, {extra}")
    totals = {k: (counts[k, True, True], counts[k, True, True] + counts[k, False, True])
              for k in range(16) if counts[k, True, True] + counts[k, False, True]}
    assert totals == {9: (0, 420), 10: (1296, 1368), 11: (1080, 1080), 12: (435, 435),
                      13: (105, 105), 14: (15, 15), 15: (1, 1)}
    return sum(decisive - ftt for ftt, decisive in totals.values())


def main():
    for n, covered, remaining in [(6, pentagon(), 10), (7, SEVEN, 17), (8, EIGHT, 30)]:
        assert is_decisive(n, covered)
        assert covered_quartets(covered) == covered
        closure = local_closure(n, covered, n - 1)
        assert len(closure) == remaining
        assert closure == anchored_closure(n, covered, n - 1)
        if n > 6:
            expected = {7: [8, 8, 8, 6, 6, 9, 9], 8: [20, 20, 20, 21, 20, 17, 21, 21]}[n]
            for v, count in enumerate(expected):
                window = tuple(x for x in range(n) if x != v)
                possible = set()
                for blocks in partitions(window):
                    transversals = {tuple(sorted(q)) for q in product(*blocks)}
                    if transversals.isdisjoint(closure):
                        possible.update(transversals)
                assert possible == set(combinations(window, 4)) - closure
                assert len(possible) == count
            assert len(list(partitions(tuple(range(n))))) == {7: 350, 8: 1701}[n]
        assert len(local_closure(n, covered, n)) == comb(n, 4)
        grown = blowup(n, covered)
        assert is_decisive(n + 1, grown)
        assert len(local_closure(n + 1, grown, n)) == comb(n + 1, 4)
        assert local_closure(n + 1, grown, n - 1) == blowup(n, closure)
        print(f"{n} taxa: {len(covered)} covered; closure at width {n - 1}: "
              f"{remaining}/{comb(n, 4)}; width {n} completes; verified one clone.")
    # Fischer and Pott's published examples use labels starting at one.
    examples = [
        (7, "1234 1256 1357 1467 3456 2457 2367 1246 1257 1345 1367 4567 2356 2347",
         [14, 14, 35]),
        (8, "1256 1278 1357 1368 1458 1467 3478 3456 2468 2457 2367 2358 1238 1246 "
            "1257 1345 1367 1478 1568 4567 3578 3468 2678 2458 2356 2347",
         [26, 26, 70, 70]),
    ]
    for n, raw, expected in examples:
        covered = {tuple(x - 1 for x in q) for q in parse(raw)}
        assert is_decisive(n, covered)
        assert [len(local_closure(n, covered, w)) for w in range(5, n + 1)] == expected
    count = census_six()
    print(f"Labelled six-taxon decisive families outside FTT: {count}")


if __name__ == "__main__":
    main()
