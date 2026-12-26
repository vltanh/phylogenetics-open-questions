"""Compare MNJ decisions with a fresh graph score for every proposed tree."""

from fractions import Fraction
from itertools import combinations
from random import Random

from mnj import enumerate_mnj


def graph(active, n):
    neighbors = {x: [] for x in range(n)}

    def add_node(children):
        parent = len(neighbors)
        neighbors[parent] = list(children)
        for child in children:
            neighbors[child].append(parent)
        return parent

    def visit(root):
        if isinstance(root, int):
            return root
        return add_node([visit(child) for child in root])

    add_node([visit(root) for root in active])
    return neighbors


def split_masks(tree, n):
    def side(first, parent):
        visited = {first}
        stack = [(first, parent)]
        while stack:
            x, previous = stack.pop()
            for y in tree[x]:
                if y != previous:
                    visited.add(y)
                    stack.append((y, x))
        return visited & set(range(n))

    full = set(range(n))
    result = set()
    for x, neighbors in tree.items():
        for y in neighbors:
            if x < y:
                portion = side(x, y)
                other = full - portion
                if min(len(portion), len(other)) >= 2:
                    result.add(min(sum(2 ** taxon for taxon in clade) for clade in (portion, other)))
    return frozenset(result)


def graph_length(tree, matrix):
    n = len(matrix)
    total = Fraction(0)
    for a in range(n):
        pending = [(a, -1, Fraction(1))]
        while pending:
            b, previous, weight = pending.pop()
            if a < b < n:
                total += matrix[a][b] * weight
            if b >= n:
                weight /= len(tree[b]) - 1
            pending.extend((c, b, weight) for c in tree[b] if c != previous)
    return total


def successors(active):
    for i, j in combinations(range(len(active)), 2):
        yield tuple(x for k, x in enumerate(active) if k not in (i, j)) + ((active[i], active[j]),)


def oracle(matrix, absolute, relative, *, beam=None, band=None, corridor=None):
    n = len(matrix)
    frontier = [(tuple(range(n)), frozenset(), graph_length(graph(tuple(range(n)), n), matrix))]
    counts = [len(frontier)]
    while frontier and len(frontier[0][0]) > 3:
        distinct = {}
        for active, _, _ in frontier:
            proposals = []
            for joined in successors(active):
                picture = graph(joined, n)
                proposals.append((joined, split_masks(picture, n), graph_length(picture, matrix)))
            best = min(s for _, _, s in proposals)
            for current in proposals:
                _, splits, score = current
                if score > best + absolute + relative * abs(best):
                    continue
                if corridor is not None and not any(
                    splits <= complete and len(complete ^ corridor[0]) <= corridor[1]
                    for complete in corridor[2]
                ):
                    continue
                stored = distinct.setdefault(splits, current)
                assert stored[2] == score
        frontier = sorted(distinct.values(), key=lambda v: (v[2], sorted(v[1])))
        if beam is not None and frontier:
            cutoff = frontier[0][2] + band
            frontier = [p for p in frontier if p[2] <= cutoff]
            kept = [frontier.pop(0)]
            while frontier and len(kept) < beam:
                index = max(range(len(frontier)),
                            key=lambda i: min(len(frontier[i][1] ^ x[1]) for x in kept))
                kept.append(frontier.pop(index))
            frontier = kept
        counts.append(len(frontier))
    counts.extend([0] * (n - 2 - len(counts)))
    return {s: length for _, s, length in frontier}, counts


def compare(matrix):
    n = len(matrix)
    unit = [[Fraction(i != j) for j in range(n)] for i in range(n)]
    all_binary, _ = oracle(unit, Fraction(0), Fraction(0))
    tolerance = Fraction(1, 5000)
    for absolute in (Fraction(0), Fraction(4, 5)):
        result, actual_counts = enumerate_mnj(matrix, absolute=absolute, relative=tolerance)
        expected, widths = oracle(matrix, absolute, tolerance)
        assert {splits: length for splits, (length, _) in result.items()} == expected
        assert actual_counts == widths
        references = sorted(all_binary, key=lambda side: sorted(side))
        for reference in (references[0], references[-1]):
            cap = min(expected.values())
            for radius in (0, 2):
                exact, _ = enumerate_mnj(matrix, absolute=absolute, relative=tolerance,
                                         reference=reference, radius=radius, max_length=cap)
                assert {splits: length for splits, (length, _) in exact.items()} == {
                    splits: length for splits, length in expected.items()
                    if len(reference ^ splits) <= radius and length <= cap
                }
                for band in (Fraction(0), Fraction(1)):
                    exact_beam, beam_widths = oracle(
                        matrix, absolute, tolerance, beam=2, band=band,
                        corridor=(reference, radius, all_binary),
                    )
                    beam, actual_widths = enumerate_mnj(
                        matrix, absolute=absolute, relative=tolerance, beam=2,
                        beam_slack=band, reference=reference, radius=radius,
                    )
                    assert {splits: length for splits, (length, _) in beam.items()} == exact_beam
                    assert actual_widths == beam_widths


def main():
    random = Random(20261206)
    for n in range(3, 7):
        for signed in (False, True):
            matrix = [[Fraction(0)] * n for _ in range(n)]
            for i, j in combinations(range(n), 2):
                matrix[i][j] = matrix[j][i] = Fraction(random.randrange(-3 if signed else 0, 8), 3)
            compare(matrix)

    matrix = [[int(i != j) for j in range(4)] for i in range(4)]
    for options in ({"beam": Fraction(3, 2)}, {"reference": {3.0}, "radius": 0},
                    {"reference": {3}, "radius": Fraction(1, 2)}):
        try:
            enumerate_mnj(matrix, **options)
        except ValueError:
            pass
        else:
            raise AssertionError(f"Accepted invalid integral input: {options}")
    print("Graph-score oracle passed for exact and beam frontiers")


if __name__ == "__main__":
    main()
