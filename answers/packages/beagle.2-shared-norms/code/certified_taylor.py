"""Sparse exact-rational certificates for least-work Taylor parameter selection."""

from dataclasses import dataclass
from fractions import Fraction
from heapq import heapify, heappop


@dataclass(frozen=True, order=True)
class Plan:
    work: int
    pass_index: int
    degree: int
    scaling: int


def choose(norms, time, thresholds, max_pass):
    """The lexicographically first least-work plan for supplied power norms."""
    incumbent = None
    for pass_index in [0, *range(2, max_pass + 1)]:
        powers = (1,) if pass_index == 0 else (pass_index, pass_index + 1)
        minimum = 1 if pass_index == 0 else pass_index * (pass_index - 1) - 1
        requirements = [(q, time**q * norms[q]) for q in powers]
        for degree, theta in thresholds:
            if degree < minimum:
                continue

            def feasible(scaling):
                return all(
                    (scaling * theta)**q >= requirement
                    for q, requirement in requirements
                )

            if feasible(1):
                scaling = 1
            else:
                lo, hi = 1, 2
                while not feasible(hi):
                    lo, hi = hi, 2 * hi
                while hi - lo > 1:
                    mid = (lo + hi) // 2
                    if feasible(mid):
                        hi = mid
                    else:
                        lo = mid
                scaling = hi

            proposal = Plan(degree * scaling, pass_index, degree, scaling)
            if incumbent is None or proposal < incumbent:
                incumbent = proposal
    return incumbent


@dataclass(frozen=True, init=False)
class SparseMatrix:
    """Canonical sparse representation with exact entries and an explicit dimension."""

    dimension: int
    entries: tuple[tuple[int, int, Fraction], ...]

    def __init__(self, dimension, entries):
        if dimension < 1:
            raise ValueError("A matrix must have at least one row and column.")
        object.__setattr__(self, "dimension", dimension)
        coefficients = {}
        for row, col, entry in entries:
            if not (0 <= row < dimension and 0 <= col < dimension):
                raise ValueError("Matrix coordinate out of range.")
            coefficients[row, col] = coefficients.get((row, col), 0) + Fraction(entry)
        object.__setattr__(self, "entries", tuple(
            (row, col, val) for (row, col), val in coefficients.items() if val
        ))

    def abs_transpose_apply(self, vector):
        result = [0] * self.dimension
        for row, col, val in self.entries:
            result[col] += abs(val) * vector[row]
        return result

    def apply(self, vector):
        result = [0] * self.dimension
        for row, col, val in self.entries:
            if vector[col]:
                result[row] += val * vector[col]
        return result


class PowerBounds:
    """Reusable bounds indexed by a fixed matrix and maximum requested power."""

    def __init__(self, matrix, max_power):
        if max_power < 1:
            raise ValueError("At least the first power is required.")
        self.matrix = matrix
        self.max_power = max_power
        self.evaluated = set()
        self.prefix_passes = 0
        envelope = [[1] * matrix.dimension]
        for _ in range(max_power):
            envelope.append(matrix.abs_transpose_apply(envelope[-1]))
        self.envelope = tuple(tuple(row) for row in envelope)
        self.lower = [1, max(envelope[1]), *([0] * (max_power - 1))]
        same_sign = (
            all(entry >= 0 for _, _, entry in matrix.entries)
            or all(entry <= 0 for _, _, entry in matrix.entries)
        )
        if same_sign:
            self.lower = [max(row) for row in envelope]
            self.heaps = [[] for _ in envelope]
        else:
            self.heaps = [[], []]
            for row in envelope[2:]:
                heap = [(-bound, col) for col, bound in enumerate(row)]
                heapify(heap)
                self.heaps.append(heap)

    def upper(self, power):
        heap = self.heaps[power]
        while heap and heap[0][1] in self.evaluated:
            heappop(heap)
        if not heap:
            return self.lower[power], None
        neg_bound, column = heap[0]
        if -neg_bound <= self.lower[power]:
            return self.lower[power], None
        return -neg_bound, column

    def _column_norms(self, column):
        vector = [0] * self.matrix.dimension
        vector[column] = 1
        norms = [1, self.envelope[1][column]]
        # No signed multiplication is needed for the first power's norm.
        if self.max_power > 1:
            vector = self.matrix.apply(vector)
            for _ in range(2, self.max_power + 1):
                vector = self.matrix.apply(vector)
                norms.append(sum(map(abs, vector)))
        return tuple(norms)

    def refine(self, columns, map_columns=map):
        """Read-only column workers, followed by a deterministic reduction."""
        pending = tuple(dict.fromkeys(j for j in columns if j not in self.evaluated))
        if any(not 0 <= j < self.matrix.dimension for j in pending):
            raise ValueError("Probe column out of range.")
        for col, norms in zip(pending, map_columns(self._column_norms, pending), strict=True):
            self.lower = [max(old, new) for old, new in zip(self.lower, norms)]
            self.evaluated.add(col)
            if self.max_power > 1:
                self.prefix_passes += self.max_power

    def plans(self, time, thresholds, max_pass=8, probe_budget=None, map_columns=map):
        """Return optimistic and guaranteed-feasible plans, equal on certification.

        The optional budget counts additional exact basis columns for this query.
        Thresholds are exact rationals. Mutable bound caches are single-owner.
        """
        time = Fraction(time)
        thresholds = sorted((degree, Fraction(theta)) for degree, theta in thresholds)
        if time < 0 or not thresholds or max_pass < 1:
            raise ValueError("Use nonnegative time, positive thresholds and at least one pass.")
        if any(degree < 1 or theta <= 0 for degree, theta in thresholds):
            raise ValueError("Degrees and thresholds must be positive.")
        if len({degree for degree, _ in thresholds}) != len(thresholds):
            raise ValueError("Degrees must be distinct.")
        if probe_budget is not None and probe_budget < 0:
            raise ValueError("Probe budget must be nonnegative.")
        if time == 0 or self.lower[1] == 0:
            exact = Plan(0, 0, 0, 1)
            return exact, exact

        max_degree = thresholds[-1][0]
        while max_pass >= 2 and max_pass * (max_pass - 1) - 1 > max_degree:
            max_pass -= 1
        last_power = max_pass + 1 if max_pass >= 2 else 1
        if last_power > self.max_power:
            raise ValueError("The cache does not cover all eligible powers.")

        initial_count = len(self.evaluated)
        while True:
            top = [self.upper(q) for q in range(last_power + 1)]
            optimistic = choose(self.lower, time, thresholds, max_pass)
            conservative = choose([bound for bound, _ in top], time, thresholds, max_pass)
            if optimistic == conservative:
                return optimistic, conservative

            powers = (optimistic.pass_index, optimistic.pass_index + 1)
            # Probe only powers whose conservative bound rules out the optimistic scaling.
            theta = dict(thresholds)[optimistic.degree]
            cols = tuple(dict.fromkeys(
                top[q][1] for q in powers
                if time**q * top[q][0] > (optimistic.scaling * theta)**q
            ))
            if not cols or None in cols:
                raise AssertionError("The exact baseline and bracket invariant guarantee progress.")
            if probe_budget is not None:
                remaining = probe_budget - (len(self.evaluated) - initial_count)
                if remaining == 0:
                    return optimistic, conservative
                cols = cols[:remaining]
            self.refine(cols, map_columns)
