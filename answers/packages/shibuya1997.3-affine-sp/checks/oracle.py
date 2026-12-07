"""Exact checks for unrestricted shape counts and projected gap runs."""

from collections import defaultdict
from fractions import Fraction
from itertools import product

from verify import AlignmentGraph, diagram


def ordered_partitions(size):
    if size == 0:
        return 1
    return sum(len(set(mapping)) == blocks
               for blocks in range(1, size + 1)
               for mapping in product(range(blocks), repeat=size))


def check_shapes():
    for words in (("AA", "B", "", "A"), ("A", "B", "C", "D")):
        graph = AlignmentGraph(words)
        seen = defaultdict(set)
        for x, shape, departures in graph.vertices:
            assert departures == 0
            seen[x].add(shape)
        expected = set(product(*(range(len(word) + 1) for word in words)))
        assert set(seen) == expected
        for x in expected:
            assert len(seen[x]) == ordered_partitions(sum(bool(n) for n in x))


def check_projection():
    graph = AlignmentGraph(("AA", "B", "X", ""), gap_open=(2, -1),
                           gap_extend=(1, 2), pair_weights=(1, 0, 0, 0, 0, 0))
    exact = graph.solve(-1)
    path = (1, 4, 1, 2)
    full = dict((masks, cost) for cost, masks in exact.paths(1000))
    # Projection to rows 0 and 1 is AA-, --B. Row 2's solo column
    # disappears, so there are two maximal runs and three gap symbols.
    t = Fraction(-1)
    assert full[path] == 2 * (2 - t) + 3 * (1 + 2*t)
    singleton = diagram(graph, t, t)
    assert [(cell.begin, cell.end) for cell in singleton] == [(t, t)]
    assert exact.possible_columns(1000)


if __name__ == "__main__":
    check_shapes()
    check_projection()
    print("Exact unrestricted shape counts, double-gap continuation, and singleton diagrams passed.")
