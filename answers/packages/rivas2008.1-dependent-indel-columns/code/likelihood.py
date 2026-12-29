"""Exact rational likelihood for an ordered, fixed alignment on a finite rooted tree."""
from fractions import Fraction as F
from itertools import product
from math import prod


GAP = -1


def reset_kernel(gamma, persistence):
    stationary = (1 - gamma, gamma)
    return tuple(tuple((int(z == t) * persistence +
                        (1 - persistence) * stationary[t])
                       for t in range(2)) for z in range(2))


class TreeColumns:
    """Root is 0; each other node follows its parent in the input order."""

    def __init__(self, parents, sampled, birth, substitution, deletion, active=()):
        self.parents = parents
        self.sampled = sampled
        self.birth = birth
        self.substitution = substitution
        self.deletion = deletion
        self.active = active
        self.alphabet_size = len(birth[0])
        children = [[] for _ in parents]
        for v, u in enumerate(parents[1:], 1):
            children[u].append(v)
        self.children = children
        self.entry = [0] * len(parents)
        self.exit = [0] * len(parents)
        rank = 0
        stack = [(0, False)]
        while stack:
            v, exiting = stack.pop()
            if exiting:
                self.exit[v] = rank
            else:
                self.entry[v] = rank
                rank += 1
                stack.append((v, True))
                stack.extend((u, False) for u in children[v])

    def descendant(self, origin, v):
        return self.entry[origin] <= self.entry[v] < self.exit[origin]

    def emission(self, origin, mask, pattern):
        observations = dict(zip(self.sampled, pattern, strict=True))
        if any(x != GAP and not self.descendant(origin, v) for v, x in observations.items()):
            return F(0)
        rates = dict(zip(self.active, mask, strict=True))
        gap = {}
        residue = {}
        for v in range(len(self.parents) - 1, origin - 1, -1):
            if not self.descendant(origin, v):
                continue
            sampled = v in observations
            observation = observations.get(v)
            gap[v] = int((not sampled or observation == GAP)
                         and all(gap[u] for u in self.children[v]))
            values = [F(int(not sampled or observation == x)) for x in range(self.alphabet_size)]
            for u in self.children[v]:
                d = rates.get(u, self.deletion[u])
                for x, row in enumerate(self.substitution[u]):
                    values[x] *= (d * gap[u] + (1 - d) *
                                  sum(s * r for s, r in zip(row, residue[u], strict=True)))
            residue[v] = values
        return dot(self.birth[origin], residue[origin])


def origin_steps(p, insertion, choices):
    """First origin denotes the root. Each choices row ranges over other origins."""
    u = tuple(((1 - iota) * p, *(iota * prob for prob in row))
              for iota, row in zip(insertion, choices, strict=True))
    stop = tuple((1 - iota) * (1 - p) for iota in insertion)
    return u, stop


def dot(left, right):
    return sum((x * y for x, y in zip(left, right, strict=True)), F(0))


def advance(row, matrix):
    return tuple(dot(row, col) for col in zip(*matrix, strict=True))


def solve(matrix, rhs):
    """Gauss–Jordan over the rationals, for multiple right-hand-side columns."""
    n = len(matrix)
    rows = [list(left) + list(right) for left, right in zip(matrix, rhs, strict=True)]
    for i in range(n):
        j = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        pivot = rows[i][i]
        rows[i] = [x / pivot for x in rows[i]]
        for j, row in enumerate(rows):
            if j == i or not row[i]:
                continue
            rows[j] = [x - row[i] * y for x, y in zip(row, rows[i], strict=True)]
    return tuple(tuple(row[n:]) for row in rows)


class ColumnModel:
    """The finite-state law, with each observed emission on the arrival state."""

    def __init__(self, tree, origins, p, insertion, choices, persistence):
        self.tree = tree
        self.origins = origins
        self.origin_matrix, end = origin_steps(p, insertion, choices)
        gamma = tuple(tree.deletion[v] for v in tree.active)
        self.kernels = (self.origin_matrix, *(reset_kernel(d, r)
                         for d, r in zip(gamma, persistence, strict=True)))
        self.states = tuple(product(range(len(origins)), *((0, 1) for _ in gamma)))
        self.index = {state: i for i, state in enumerate(self.states)}
        self.initial = tuple(F(o == 0) * prod(d if m else 1 - d
                             for d, m in zip(gamma, mask, strict=True))
                             for o, *mask in self.states)
        self.stop = tuple(end[o] for o, *_ in self.states)

    def emission(self, pattern):
        return tuple(self.tree.emission(self.origins[o], mask, pattern)
                     for o, *mask in self.states)

    def matrix(self):
        return tuple(tuple(prod(kernel[x][y] for kernel, x, y in
                                zip(self.kernels, old, new, strict=True))
                           for new in self.states) for old in self.states)

    def step(self, vector, *, backward=False):
        """Contract one state coordinate at a time to avoid the full matrix."""
        out = tuple(vector)
        for axis, kernel in enumerate(self.kernels):
            weights = kernel if backward else tuple(zip(*kernel, strict=True))
            next_vector = []
            for state in self.states:
                coord = state[axis]
                sources = (self.index[state[:axis] + (x,) + state[axis + 1:]]
                           for x in range(len(kernel)))
                next_vector.append(dot(weights[coord], (out[x] for x in sources)))
            out = tuple(next_vector)
        return out

    def likelihood(self, word, max_hidden=None):
        if max_hidden is not None and max_hidden < 0:
            raise ValueError("max_hidden must be nonnegative")
        word = tuple(tuple(pattern) for pattern in word)
        blank = (GAP,) * len(self.tree.sampled)
        if blank in word:
            return F(0), None if max_hidden is None else F(0)
        empty = self.emission(blank)
        if max_hidden is None:
            matrix = self.matrix()
            size = len(matrix)
            identity = tuple(tuple(F(i == j) for j in range(size)) for i in range(size))
            residual = tuple(tuple(eye - entry * emission for eye, entry, emission in
                                   zip(irow, mrow, empty, strict=True))
                             for irow, mrow in zip(identity, matrix, strict=True))
            closure = solve(residual, identity)
        row = self.initial
        for pattern in (*word, None):
            if max_hidden is None:
                row = advance(row, closure)
            else:
                term = row
                for _ in range(max_hidden):
                    term = tuple(a * b for a, b in zip(self.step(term), empty, strict=True))
                    row = tuple(a + b for a, b in zip(row, term, strict=True))
            if pattern is not None:
                row = tuple(a * b for a, b in zip(self.step(row), self.emission(pattern),
                                                  strict=True))
        if max_hidden is None:
            return dot(row, self.stop), None
        u = max(self.step(empty, backward=True))
        return dot(row, self.stop), (len(word) + 1) * u ** (max_hidden + 1)
