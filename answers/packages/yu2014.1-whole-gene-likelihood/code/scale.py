"""Deterministic stress cases for timing and structural comparisons."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from time import perf_counter

from dated import histories
from genes import Arc, Compiler, Network, Node
from tape import Tape


def ladder(n, first, second):
    """Taxon zero enters a hybrid with parents along an ordered chain of splits."""
    if not 0 <= first < second < n:
        raise ValueError("invalid donor positions")
    leaves = iter(range(2, n))
    lineage = [n if j in (first, second) else next(leaves) for j in range(n)]
    parents = {i: n+1+j for j, i in enumerate(lineage) if i != n}
    rows = [Node(Arc(n, 1)), Node(Arc(n+1, 1))]
    rows.extend(Node(Arc(parents[i], 1)) for i in range(2, n))
    rows.append(Node(Arc(n+1+first, 1), Arc(n+1+second, 1), "g"))
    rows.extend(Node(Arc(j+1, f"x{j}")) for j in range(n+1, 2*n))
    return Network(tuple(rows))


def gene(n, rank):
    leaves = iter(range(2, n))
    tree = 1
    for j in range(n-1):
        tree = (tree, 0 if j == rank else next(leaves))
    return tree


def stress(n=18, loci=100000, steps=5):
    """Fit a finite family with stated frequencies of repeated complete gene trees."""
    tape = Tape()
    compiler = Compiler(tape)
    s = tuple(range(n))
    trees = (gene(n, 0), gene(n, n//2), gene(n, n-2))
    freq = (loci//4, loci//4, loci-2*(loci//4))
    start = perf_counter()
    models = {}
    for i, j in ((0, n//2), (0, n-1), (n//2, n-1)):
        net = ladder(n, i, j)
        counts = Counter()
        for t, m in zip(trees, freq):
            counts[compiler.locus(net, s, [t])] += m
        models[i, j] = counts
    built = perf_counter()
    report = {}
    for key, counts in models.items():
        x = dict.fromkeys(tape.names, 0.5)
        before = tape.log_score(x, counts)
        for _ in range(steps):
            x = tape.step(x, counts, exact=False)
        after = tape.log_score(x, counts)
        if not after > before:
            raise ArithmeticError("failed numerical ascent")
        report[key] = (before/loci, after/loci)
    print(f"n={n}, loci={loci}, gates={len(tape.gates)}")
    print(f"compile={built-start:.3f}s, fit={perf_counter()-built:.3f}s")
    print(f"mean log scores {report}")
    return report


def binary_trees(leaves):
    """All labelled rooted binary trees, using the first leaf to orient each split."""
    if len(leaves) == 1:
        yield leaves[0]
        return
    for mask in range(1, 2**len(leaves)-1, 2):
        left = tuple(i for j, i in enumerate(leaves) if mask >> j & 1)
        right = tuple(i for i in leaves if i not in left)
        yield from product(binary_trees(left), binary_trees(right))


def distinct_stress(n=6):
    """Use every labelled binary gene tree once on a sample with one lineage per taxon."""
    s = tuple(range(n))
    tape = Tape()
    compiler = Compiler(tape)
    start = perf_counter()
    trees = list(binary_trees(s))
    networks = (ladder(n, 0, n//2), ladder(n, 0, n-1), ladder(n, n//2, n-1))
    profiles = [Counter(compiler.locus(net, s, [tree]) for tree in trees) for net in networks]
    built = perf_counter()
    x = dict.fromkeys(tape.names, Q(1, 2))
    val = tape.forward(x)
    for scores in profiles:
        assert sum(val[r]*count for r, count in scores.items()) == 1
        y = tape.step(x, scores, exact=False)
        assert tape.log_score(y, scores) > tape.log_score(x, scores)
    print(f"n={n}, distinct trees={len(trees)}, gates={len(tape.gates)}")
    print(f"compile={built-start:.3f}s, normalize and fit={perf_counter()-built:.3f}s")


def dated_stress(n=100):
    """An interior common-clock cell on a large labelled caterpillar."""
    if n < 3:
        raise ValueError("expected at least three tips")
    # Each gene merger follows the matching population join before the next join.
    s = tuple(range(n))
    cell = tuple((n+j,) for j in range(n-1))
    rows = (Node(Arc(n, 1)), Node(Arc(n, 1))) + tuple(
        Node(Arc(n+i-1, 1)) for i in range(2, n)) + tuple(
        Node(Arc(j+1, 1)) for j in range(n, 2*n-2))
    net = Network(rows)
    events = tuple(((1 << j)-1, 1 << j) for j in range(1, n))
    (history,) = histories(net, n, s, cell, events)
    assert history.hazard == (0, 1)*(n-1)
    tape = Tape()
    score = history.score(tape, (Q(1, 2),)*(2*n-2))
    assert tape.forward({})[score] == Q(1, 2)**(n-1)
    print(f"Checked the exact dated density for {n} samples.")


if __name__ == "__main__":
    distinct_stress()
    stress(n=25, loci=1000000)
    dated_stress()
