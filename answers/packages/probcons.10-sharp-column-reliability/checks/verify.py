"""Exact small-instance checks of the partition and cut programs, without dependencies."""

from fractions import Fraction
from itertools import combinations
from math import comb


def partitions(n):
    if n == 0:
        yield ()
        return
    last = n - 1
    for part in partitions(last):
        yield part + ((last,),)
        for index, block in enumerate(part):
            yield part[:index] + (block + (last,),) + part[index + 1 :]


def incidence(n, part):
    return tuple(
        int(any(i in block and j in block for block in part))
        for i, j in combinations(range(n), 2)
    )


def count_dp(n):
    counts = [{0}]
    for j in range(1, n + 1):
        counts.append({
            x + comb(b, 2)
            for b in range(1, j + 1)
            for x in counts[j - b]
        })
    return counts


def solve_basis(columns, targets):
    """Gauss-Jordan solve for several exact targets with one square basis."""
    size = len(columns)
    matrix = [
        [Fraction(column[row]) for column in columns]
        + [target[row] for target in targets]
        for row in range(size)
    ]
    for i in range(size):
        pivot = next((j for j in range(i, size) if matrix[j][i]), None)
        if pivot is None:
            return ()
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        entry = matrix[i][i]
        if entry != 1:
            matrix[i] = [x / entry for x in matrix[i]]
        for j in range(size):
            if j != i and matrix[j][i]:
                factor = matrix[j][i]
                matrix[j] = [x - factor * y for x, y in zip(matrix[j], matrix[i])]
    return zip(*(row[size:] for row in matrix))


def basic_objectives(columns, targets, payoffs):
    # The test matrices have full row rank; any independent support extends
    # to a square basis padded by zero coefficients.
    answers = [set() for _ in targets]
    size = len(columns[0])
    for indices in combinations(range(len(columns)), size):
        basis = [columns[k] for k in indices]
        for result, weights in zip(answers, solve_basis(basis, targets)):
            if all(w >= 0 for w in weights):
                result.add(sum(weights[i] * payoffs[k] for i, k in enumerate(indices)))
    return answers


def check_small_lp():
    n = 4
    edges = list(combinations(range(n), 2))
    parts = list(partitions(n))
    assert len(set(parts)) == 15
    atom = {part: incidence(n, part) for part in parts}
    all_correct = [int(len(part) == 1) for part in parts]
    cuts = [
        tuple(1 - value for value in atom[part])
        for part in parts if len(part) == 2
    ]
    assert len(set(cuts)) == 2 ** (n - 1) - 1
    for part, vector in atom.items():
        for (i, j), match in zip(edges, vector):
            cut_sum = sum((i in block) != (j in block) for block in part)
            assert 2 * (1 - match) == cut_sum
    hub = tuple(Fraction(2 if i == 0 else 1, 3) for i, _ in edges)
    incoherent = tuple(Fraction(1, 2) if i == 0 else Fraction(0) for i, _ in edges)
    for trio in combinations(range(n), 3):
        values = [incoherent[edges.index(edge)] for edge in combinations(trio, 2)]
        assert all(sum(values) - 2 * omitted <= 1 for omitted in values)
    # This coherent input gives a strictly positive cut lower bound.
    asymmetric = tuple(
        Fraction(7, 10) + Fraction(2, 10) * x + Fraction(1, 10) * y
        for x, y in zip(atom[((0, 1), (2, 3))], atom[((0, 1, 2), (3,))])
    )
    targets = [hub, incoherent, asymmetric]
    targets += [(p,) * len(edges) for p in map(Fraction, ("0", "1/4", "1/2", "3/4", "1"))]
    partition_lp = basic_objectives(
        [(1, *atom[part]) for part in parts],
        [(Fraction(1), *target) for target in targets],
        all_correct,
    )
    cut_lp = basic_objectives(
        cuts, [tuple(1 - p for p in target) for target in targets], [1] * len(cuts)
    )
    assert partition_lp[0] == {0}
    assert not partition_lp[1]
    assert min(partition_lp[2]) > 0
    for index in [0, *range(2, len(targets))]:
        assert min(partition_lp[index]) == max(0, 1 - max(cut_lp[index]))
    for target, values in zip(targets[3:], partition_lp[3:]):
        p = target[0]
        assert min(values) == max(0, 1 - 2 * (1 - p))
        assert max(values) == p


def check_thresholds():
    for n, counts in enumerate(count_dp(7)):
        assert counts == {sum(comb(len(block), 2) for block in part) for part in partitions(n)}
        m = comb(n, 2)
        for threshold in range(1, m + 1):
            a = max(x for x in counts if x < threshold)
            b = min(x for x in counts if x >= threshold)
            for mean_twice in range(2 * m + 1):
                mean = Fraction(mean_twice, 2)
                # Any vertex of a one-moment simplex uses at most two atoms.
                tail_values = [Fraction(int(mean >= threshold))] if mean in counts else []
                for x, y in combinations(sorted(counts), 2):
                    if x <= mean <= y:
                        right = (mean - x) / (y - x)
                        tail_values.append((1 - right) * int(x >= threshold) + right * int(y >= threshold))
                assert min(tail_values) == max(0, (mean - a) / (m - a))
                assert max(tail_values) == min(1, mean / b)


if __name__ == "__main__":
    check_small_lp()
    check_thresholds()
    print("Exact partition and cut LP endpoints, incoherence, and threshold counts verified.")
