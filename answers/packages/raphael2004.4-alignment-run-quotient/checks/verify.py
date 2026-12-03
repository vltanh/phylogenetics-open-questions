"""Cross-check literal components, quotient edges, and low-memory cases."""

from collections import defaultdict
from itertools import accumulate
from random import Random

from quotient import PackedGraph, PeriodicGraph, Run, TiledGraph, build


def reference(lengths, runs):
    starts = tuple(accumulate((0, *lengths)))
    graph = [[] for _ in range(starts[-1])]
    for run in runs:
        for offset in range(run.length):
            i = starts[run.row] + run.start + offset
            j = starts[run.target] + run.target_start + (
                run.length - 1 - offset if run.reverse else offset
            )
            graph[i].append(j)
            graph[j].append(i)
    label = [None] * len(graph)
    for x in range(len(label)):
        if label[x] is not None:
            continue
        pending = [x]
        label[x] = x
        while pending:
            for y in graph[pending.pop()]:
                if label[y] is None:
                    label[y] = x
                    pending.append(y)
    labels = tuple(tuple(label[starts[row]:starts[row+1]]) for row in range(len(lengths)))
    edges = []
    for row, selected in enumerate(labels):
        if not selected:
            continue
        edges.append((row, -1, -(2*row+1), selected[0], 0))
        edges.extend((row, i, a, b, 1) for i, (a, b) in enumerate(zip(selected, selected[1:])))
        edges.append((row, len(selected)-1, selected[-1], -(2*row+2), 0))
    return labels, edges


def check(lengths, runs):
    labels, edges = reference(lengths, runs)
    compact = TiledGraph(lengths, runs)
    for graph in (compact, PackedGraph(lengths, runs), build(lengths, runs, cut_limit=2)):
        actual = tuple(tuple(graph.label(row, i) for i in range(n))
                       for row, n in enumerate(lengths))
        assert actual == labels, (lengths, runs, actual, labels)
        assert list(graph.edge_occurrences()) == edges
    occurrences = defaultdict(list)
    for row, selected in enumerate(labels):
        for i, label in enumerate(selected):
            occurrences[label].append((row, i))
    for label, expected in occurrences.items():
        assert sorted(compact.occurrences(label)) == expected
    outgoing = defaultdict(list)
    for edge in edges:
        outgoing[edge[2]].append(edge)
    for label, expected in outgoing.items():
        assert sorted(compact.outgoing(label)) == sorted(expected)
    return len(edges)


def exercise_large():
    length = 10_000_000
    lengths = (length, length, length)
    runs = (Run(0, 0, 1, 0, length), Run(1, 0, 2, 0, length))
    graph = build(lengths, runs)
    assert len(graph.tiles) == 3
    for i in (0, 1, length // 2, length - 2, length - 1):
        assert all(graph.label(row, i) == i for row in range(3))
        assert list(graph.occurrences(i)) == [(row, i) for row in range(3)]
        assert len(list(graph.outgoing(i))) == 3

    repeats = (Run(0, 0, 0, 4, length-4), Run(0, 0, 0, 6, length-6))
    graph = build((length,), repeats)
    assert isinstance(graph, PeriodicGraph)
    assert graph.period == 2
    assert graph.label(0, length - 1) == 1

    n = 200_000
    fallback = build((n, n), (Run(0, 0, 1, 0, n),), cut_limit=2)
    assert isinstance(fallback, PackedGraph)
    assert fallback.label(1, n - 1) == n - 1
    assert fallback.labels.itemsize == 4
    print(f"{sum(lengths):,} collinear residues use three interval records.")
    print(f"{length:,} periodic residues use one period and no stored labels.")
    print(f"Packed fallback stores {len(fallback.labels) * fallback.labels.itemsize:,} label bytes.")


def main():
    rng = Random(11704)
    cases = [
        ((9,), (Run(0, 0, 0, 0, 9, True),)),
        ((4, 8), (Run(0, 0, 1, 2, 4), Run(1, 0, 1, 2, 4, True))),
        ((6,), (Run(0, 0, 0, 1, 5),)),
        ((12,), (Run(0, 0, 0, 4, 8), Run(0, 0, 0, 6, 6))),
        ((0, 1, 0, 1), (Run(1, 0, 3, 0, 1),)),
        ((4, 4), (Run(0, 0, 1, 0, 4, True), Run(0, 0, 1, 0, 4))),
    ]
    for _ in range(2500):
        lengths = tuple(rng.randrange(1, 13) for _ in range(rng.randrange(1, 5)))
        runs = []
        for _ in range(rng.randrange(0, 10)):
            i, j = (rng.randrange(len(lengths)) for _ in range(2))
            n = rng.randrange(1, min(lengths[i], lengths[j]) + 1)
            starts = (rng.randrange(lengths[i]-n+1), rng.randrange(lengths[j]-n+1))
            runs.append(Run(i, starts[0], j, starts[1], n, bool(rng.randrange(2))))
        cases.append((lengths, tuple(runs)))
    total = sum(check(lengths, runs) for lengths, runs in cases)
    print(f"Compared {total:,} labelled edge occurrences over {len(cases):,} cases.")
    exercise_large()


if __name__ == "__main__":
    main()
