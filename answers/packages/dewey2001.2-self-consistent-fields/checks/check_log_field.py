"""Check the mean-field objective by direct enumeration of center paths."""

from decimal import Decimal, localcontext
from itertools import product
from math import prod

from verify import alignments, weight


def slots(path):
    """Read the indexed matches at each center position."""
    result = []
    row = 0
    for center_step, row_step in path:
        if center_step:
            result.append(row if row_step else None)
        row += row_step
    return tuple(result)


def check_log_field():
    with localcontext() as context:
        context.prec = 70
        eps = Decimal("1e-62")
        center = 2
        rows = [alignments((center, length)) for length in (1, 2, 0)]
        placements = [[slots(path) for path in row] for row in rows]
        logs = []
        for row in rows:
            row_weights = [weight(path) for path in row]
            logs.append([(Decimal(w.numerator) / Decimal(w.denominator)).ln()
                         for w in row_weights])

        def slot_score(a, b):
            if a is None or b is None:
                return Decimal(0)
            return Decimal(1 + (a + b) % 3) / 100

        def edge_score(i, p, j, q):
            return sum(slot_score(a, b) for a, b in zip(placements[i][p], placements[j][q]))

        choices = list(product(*(range(len(row)) for row in rows)))
        energies = {
            paths: (sum(logs[i][p] for i, p in enumerate(paths))
                    + sum(edge_score(i, paths[i], j, paths[j])
                          for i in range(len(rows)) for j in range(i + 1, len(rows))))
            for paths in choices
        }

        def normalize(values):
            total = sum(values)
            return [value / total for value in values]

        def objective(laws):
            expectation = sum(
                prod(laws[i][p] for i, p in enumerate(paths)) * energy
                for paths, energy in energies.items()
            )
            entropy = -sum(value * value.ln() for row in laws for value in row if value)
            return expectation + entropy

        def row_update(i, laws):
            return normalize([
                (base + sum(laws[j][q] * edge_score(i, p, j, q)
                            for j in range(len(rows)) if j != i
                            for q in range(len(rows[j])))).exp()
                for p, base in enumerate(logs[i])
            ])

        def maximum_tv(p, q):
            return max(sum(abs(a - b) for a, b in zip(left, right)) / 2
                       for left, right in zip(p, q))

        laws = [[Decimal(p == 0) for p in range(len(row))] for row in rows]
        reverse = [[Decimal(p == len(row) - 1) for p in range(len(row))] for row in rows]
        for _ in range(3):
            for i in range(len(rows)):
                before = objective(laws)
                new = row_update(i, laws)
                gain = sum(a * (a.ln() - b.ln()) for a, b in zip(laws[i], new) if a)
                laws[i] = new
                assert abs(objective(laws) - before - gain) < eps
                assert gain >= -eps
            distance = maximum_tv(laws, reverse)
            left_step = [row_update(i, laws) for i in range(len(rows))]
            right_step = [row_update(i, reverse) for i in range(len(rows))]
            contraction = Decimal(center * (len(rows) - 1)) * Decimal(".03") / 2
            assert maximum_tv(left_step, right_step) <= contraction * distance + eps
            reverse = right_step


if __name__ == "__main__":
    check_log_field()
    print("Direct enumeration agrees with the log-field coordinate gain and contraction bound.")
