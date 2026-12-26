"""Exact optimal alignment regions, including ties, for symmetric scores."""

from fractions import Fraction
from itertools import combinations_with_replacement

import z3


def rational(value):
    if not isinstance(value, (Fraction, int)):
        raise TypeError("Use int or Fraction for scores")
    return Fraction(value)


def real(value):
    x = rational(value)
    return z3.RealVal(f"{x.numerator}/{x.denominator}")


class Grid:
    """Local alignment paths with a charge per gap run and per gap letter."""

    def __init__(self, x, y, alphabet=None):
        letters = set(x) | set(y)
        if alphabet is not None:
            alphabet = set(alphabet)
            if not letters.issubset(alphabet):
                raise ValueError("Input letter outside alphabet")
            letters = alphabet
        self.pairs = tuple(combinations_with_replacement(sorted(letters), 2))
        states = [(i, j, last)
                  for i in range(len(x)+1) for j in range(len(y)+1)
                  for last in "PXY" if last == "P" or (i if last == "X" else j)]
        index = {state: v for v, state in enumerate(states, start=1)}
        self.end = len(states) + 1
        self.vertices = range(self.end + 1)
        self.edges = []
        self.out = [[] for _ in self.vertices]
        self.into = [[] for _ in self.vertices]

        def add(u, v, move, pair=None, opening=0, gap=0):
            assert u < v
            self.out[u].append(len(self.edges))
            self.into[v].append(len(self.edges))
            self.edges.append((u, v, move, pair, opening, gap))

        for i, j, last in states:
            u = index[i, j, last]
            if last == "P":
                add(0, u, "start")
            add(u, self.end, "end")
            if i < len(x) and j < len(y):
                pair = tuple(sorted((x[i], y[j])))
                add(u, index[i+1, j+1, "P"], "P", pair)
            if i < len(x):
                add(u, index[i+1, j, "X"], "X", None, int(last != "X"), 1)
            if j < len(y):
                add(u, index[i, j+1, "Y"], "Y", None, int(last != "Y"), 1)
        self.states = (None, *states, None)

    def weights(self, scores, opening=0, extension=1):
        return [scores[pair] if pair is not None else -opening * o - extension * g
                for _, _, _, pair, o, g in self.edges]

    def locate(self, scores, opening=0, extension=1):
        """Return the optimum and the union of edges on maximizing paths."""
        if rational(opening) < 0 or rational(extension) < 0:
            raise ValueError("Gap costs must be nonnegative")
        w = self.weights({p: rational(scores[p]) for p in self.pairs},
                         rational(opening), rational(extension))
        left = [0] * len(self.vertices)
        right = left.copy()
        for v in self.vertices[1:]:
            left[v] = max(left[self.edges[e][0]]+w[e] for e in self.into[v])
        for u in self.vertices[-2::-1]:
            right[u] = max(right[self.edges[e][1]]+w[e] for e in self.out[u])
        return left[-1], frozenset(i for i, (u, v, *_) in enumerate(self.edges)
                                   if left[u]+w[i]+right[v] == left[-1])


class Diagram:
    """Linear constraints on scores and potentials with Boolean edge labels."""

    def __init__(self, grid, opening=0, extension=1):
        self.grid = grid
        self.solver = z3.SolverFor("QF_LRA")
        self.score = {p: z3.FreshReal("s") for p in grid.pairs}
        self.opening = z3.FreshReal("o") if opening is None else real(opening)
        self.extension = z3.FreshReal("g") if extension is None else real(extension)
        self.solver.add(self.opening >= 0, self.extension >= 0)
        h = [z3.FreshReal("h") for _ in grid.vertices]
        self.potential = h
        self.active = a = [z3.FreshBool("a") for _ in grid.edges]
        self.solver.add(h[0] == 0, z3.Or(a))
        w = grid.weights(self.score, self.opening, self.extension)
        for e, (u, v, *_) in enumerate(grid.edges):
            slack = h[v] - h[u] - w[e]
            self.solver.add(slack >= 0, a[e] == (slack == 0))
        for v in grid.vertices[1:-1]:
            self.solver.add(z3.Or([a[i] for i in grid.into[v]]) ==
                            z3.Or([a[i] for i in grid.out[v]]))

    def label(self, support):
        """A constraint for the exact set of optimal edges."""
        support = frozenset(support)
        if not support <= set(range(len(self.active))):
            raise ValueError("Invalid edge index")
        return z3.And([bit if i in support else z3.Not(bit)
                       for i, bit in enumerate(self.active)])

    def cells(self, *, prefix_search=False):
        """Enumerate each feasible label once. Each query starts a fresh search."""
        solver = z3.SolverFor("QF_LRA")
        solver.add(*self.solver.assertions())
        for m in self._models(solver, prefix_search):

            def number(term):
                value = m.eval(term, model_completion=True)
                return Fraction(value.numerator_as_long(), value.denominator_as_long())

            scores = {p: number(t) for p, t in self.score.items()}
            opening, extension = number(self.opening), number(self.extension)
            support = frozenset(i for i, t in enumerate(self.active) if z3.is_true(m.eval(t)))
            if self.grid.locate(scores, opening, extension) != (number(self.potential[-1]), support):
                raise ArithmeticError("Witness failed the exact path check")
            yield support, scores, opening, extension
            if not prefix_search:
                solver.add(z3.Not(self.label(support)))

    def _models(self, solver, prefix_search):
        trail = []
        while True:
            result = solver.check(*trail)
            if result == z3.unknown:
                raise RuntimeError(solver.reason_unknown())
            if result == z3.sat:
                if not prefix_search:
                    yield solver.model()
                    continue
                if len(trail) < len(self.active):
                    trail.append(z3.Not(self.active[len(trail)]))
                    continue
                yield solver.model()
            while trail and not z3.is_not(trail[-1]):
                trail.pop()
            if not trail:
                return
            trail[-1] = self.active[len(trail)-1]
