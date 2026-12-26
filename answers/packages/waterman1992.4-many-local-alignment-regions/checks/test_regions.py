"""Compare the diagram against complete paths and synthesize a protein cell."""

from itertools import product

import z3

from regions import Diagram, Grid


def paths(x, y):
    """Enumerate local paths from each start without using the grid."""
    def walk(i, j, moves, terms):
        yield moves, terms
        if i < len(x) and j < len(y):
            pair = tuple(sorted((x[i], y[j])))
            yield from walk(i+1, j+1, moves+"P", terms+[pair])
        if i < len(x):
            yield from walk(i+1, j, moves+"X", terms+["X"])
        if j < len(y):
            yield from walk(i, j+1, moves+"Y", terms+["Y"])

    for i, j in product(range(len(x)+1), range(len(y)+1)):
        for moves, terms in walk(i, j, "", []):
            yield (i, j, moves), terms


def decode(grid, active):
    def walk(u, moves):
        for e in grid.out[u]:
            if e in active:
                _, v, kind, *_ = grid.edges[e]
                if kind == "end":
                    yield moves
                else:
                    yield from walk(v, moves + kind)

    for e in grid.out[0]:
        if e in active:
            start = grid.edges[e][1]
            for moves in walk(start, ""):
                yield (*grid.states[start][:2], moves)


def exhaustive(x, y, opening, extension):
    scores = {}
    best = z3.Real("opt")
    solver = z3.SolverFor("QF_LRA")
    o = z3.Real("open") if opening is None else opening
    g = z3.Real("extend") if extension is None else extension
    solver.add(o >= 0, g >= 0)
    labels = {}
    for label, steps in paths(x, y):
        total = z3.RealVal(0)
        for i, term in enumerate(steps):
            if isinstance(term, tuple):
                scores.setdefault(term, z3.FreshReal("pair"))
                total += scores[term]
            else:
                total -= g
                if not i or steps[i-1] != term:
                    total -= o
        solver.add(best >= total)
        labels[label] = (best == total)
    solver.add(z3.Or(list(labels.values())))
    result = set()
    while True:
        status = solver.check()
        if status == z3.unsat:
            return result
        assert status == z3.sat
        m = solver.model()
        winners = frozenset(key for key, term in labels.items() if z3.is_true(m.eval(term)))
        result.add(winners)
        solver.add(z3.Or([z3.Not(t) if key in winners else t for key, t in labels.items()]))


def compare(x, y, o=0, g=1):
    grid = Grid(x, y)
    exact = exhaustive(x, y, o, g)
    observed = set()
    for support, scores, opening, extension in Diagram(grid, o, g).cells():
        winners = frozenset(decode(grid, support))
        assert winners not in observed
        observed.add(winners)
        assert grid.locate(scores, opening, extension)[1] == support
    assert observed == exact
    streaming = [frozenset(decode(grid, support))
                 for support, *_ in Diagram(grid, o, g).cells(prefix_search=True)]
    assert len(streaming) == len(exact) and set(streaming) == exact
    print(repr((x, y, o, g)), len(exact))


def marker_ties():
    from verify import best_with_summaries, make_words

    pairs, x, y = make_words(2)
    grid = Grid(x, y)
    d = len(pairs)
    observed = set()
    for levels in product((-3, -2, -1), repeat=d):
        matrix = {p: -3 for p in grid.pairs}
        matrix[0, 0] = 2*d + 1
        matrix.update(zip(pairs, levels))
        value, label = grid.locate(matrix)
        opt, summaries = best_with_summaries(x, y, lambda a, b: matrix[min(a,b), max(a,b)])
        assert opt == value == (d+1)*(2*d+1) + sum(max(t, -2) for t in levels)
        expected = {(d + 1, 0, 0, *bits, 2*(d-sum(bits)))
                    for bits in product((0, 1), repeat=d)
                    if all(v == -2 or bit == (v > -2) for v, bit in zip(levels, bits))}
        assert summaries == expected
        observed.add(label)
    assert len(observed) == 3**d
    print("Marker ties pass")


def protein():
    alphabet = "ACDEFGHIKLMNPQRSTVWY"
    grid = Grid(alphabet, alphabet)
    matrix = {p: 3 if p[0] == p[1] else -2 for p in grid.pairs}
    best, target = grid.locate(matrix, opening=2, extension=1)
    assert best == 60
    d = Diagram(grid, None, None)
    assert len(d.score) == 210
    d.solver.add(d.label(target), d.opening >= 1, d.extension >= 1)
    for (a, b), score in d.score.items():
        d.solver.add(score >= -4, score <= 4)
        if a == b:
            d.solver.add(score >= 1)
    d.solver.add(d.score["A", "C"] >= 1, d.score["C", "D"] >= 1)
    support, example, o, g = next(d.cells())
    assert support == target and example != matrix
    assert list(decode(grid, support)) == [(0, 0, "P"*len(alphabet))]
    assert grid.locate(example, o, g)[1] == target
    print("Protein witness passes")


if __name__ == "__main__":
    compare("", "")
    compare("A", "")
    compare("A", "B")
    compare("AC", "CA")
    compare("AC", "CA", None, None)
    compare("AAA", "AA", 1, 0)
    compare("ACA", "AAA")
    marker_ties()
    protein()
