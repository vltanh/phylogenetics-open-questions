"""Audit profile support and balance by enumerating complete synthetic alignments."""

from fractions import Fraction as Q
from itertools import combinations
from random import Random

from realign import MergeTable, accept_ratio, hybrid_step, local_neighbors, merge, project


def columns_to_rows(columns, count):
    return tuple("".join(column[i] for column in columns) for i in range(count))


def alignments(words):
    """Grow each column by choosing a nonempty subset of the remaining row heads."""
    def generate(offsets):
        remaining = [i for i, start in enumerate(offsets) if start < len(words[i])]
        if not remaining:
            yield ()
            return
        for size in range(1, len(remaining) + 1):
            for occupied in combinations(remaining, size):
                column = tuple(words[i][start] if i in occupied else "-"
                               for i, start in enumerate(offsets))
                following = tuple(start + (i in occupied) for i, start in enumerate(offsets))
                for suffix in generate(following):
                    yield (column,) + suffix

    return tuple(generate((0,) * len(words)))


def restrict(columns, selected):
    projected = (tuple(column[i] for i in selected) for column in columns)
    return tuple(column for column in projected if any(symbol != "-" for symbol in column))


def substitution(a, b):
    return -2 if a == b else 3


def pair_score(columns, left, right):
    visible = restrict(columns, (left, right))
    signs = [0 if "-" not in c else (1 if c[0] == "-" else -1) for c in visible]
    singles = sum(s != 0 and (i == 0 or signs[i-1] != s)
                  and (i == len(signs)-1 or signs[i+1] != s) for i, s in enumerate(signs))
    return sum(substitution(*c) if s == 0 else 2 for c, s in zip(visible, signs)) + 3 * singles


def project_transition(columns, left, right):
    return tuple((int(any(c[i] != "-" for i in left)), int(any(c[i] != "-" for i in right)))
                 for c in columns)


def check_fibers(words):
    target = Q(2, 3)
    proposal = Q(4, 5)
    states = alignments(words)
    pairs = tuple(combinations(range(len(words)), 2))
    energies = {a: sum(pair_score(a, i, j) for i, j in pairs) for a in states}
    cuts = [(0,), tuple(range(len(words) // 2))]
    cuts = list(dict.fromkeys(cuts))
    local_mass = Q(1, 3)
    k = len(words)
    transition = {a: {b: Q(0) for b in states} for a in states}
    # The final profile mark uses state-dependent selection and can have zero reverse mass.
    profile = {a: ((1 - local_mass) if len(a) % 2 else 0) for a in states}
    padding = (3 * k + 1) * sum(map(len, words))
    for a in states:
        row_a = columns_to_rows(a, k)
        neighbors = local_neighbors(row_a)
        assert len(neighbors) <= padding
        for row_b in neighbors:
            b = tuple(zip(*row_b))
            assert b in energies and row_a in local_neighbors(row_b)
            transition[a][b] += local_mass / padding * min(Q(1), target**(energies[b] - energies[a]))
        for mark, left in enumerate(cuts):
            right = tuple(i for i in range(k) if i not in left)
            u, v = restrict(a, left), restrict(a, right)
            fiber = tuple(b for b in states if restrict(b, left) == u and restrict(b, right) == v)
            assert a in fiber
            cross = {b: sum(pair_score(b, i, j) for i in left for j in right) for b in fiber}
            assert len({energies[b] - cross[b] for b in fiber}) == 1
            first, second = columns_to_rows(u, len(left)), columns_to_rows(v, len(right))
            assert (project(row_a, left), project(row_a, right)) == (first, second)
            paths = {project_transition(b, left, right): b for b in fiber}
            assert len(paths) == len(fiber)
            weight = sum(proposal**price for price in cross.values())
            methods = ("patterns", "history") if len(left) == 1 else ("patterns",)
            for method in methods:
                table = MergeTable(first, second, substitution, 2, 3, proposal, method)
                assert table.mass == weight and table.minimum == min(cross.values())
                assert table.traceback() in paths
                for path, b in paths.items():
                    assert table.path_cost(path) == cross[b]
                    row_b = columns_to_rows(b, k)
                    assert merge(first, second, path) == tuple(row_b[i] for i in left + right)
            pa = (profile[a] if mark == 0 else 1 - local_mass - profile[a]) if len(cuts) == 2 else 1 - local_mass
            if not pa:
                continue
            for b in fiber:
                pb = (profile[b] if mark == 0 else 1 - local_mass - profile[b]) if len(cuts) == 2 else 1 - local_mass
                direct = min(pa * proposal**cross[b] / weight,
                             pb * proposal**cross[a] / weight * target**(energies[b] - energies[a]))
                ratio = accept_ratio(target, proposal, energies[a], energies[b], pa, pb)
                assert direct == pa * proposal**cross[b] / weight * ratio
                transition[a][b] += direct
        unspent = 1 - sum(transition[a].values())
        assert unspent >= 0
        transition[a][a] += unspent
    for a in states:
        assert sum(transition[a].values()) == 1
        for b in states:
            assert target**energies[a] * transition[a][b] == target**energies[b] * transition[b][a]


def check_invalid_inputs():
    for call in [
        lambda: MergeTable(("-",), ("X",), substitution, 2, 3, method="history"),
        lambda: MergeTable(("XX", "X"), ("Y",), substitution, 2),
        lambda: merge(("X",), ("Y",), [(0, 0), (1, 1)]),
        lambda: merge(("X",), ("Y",), [(1, 0)]),
        lambda: hybrid_step(("X", "Y"), [(0, 0)], substitution, 2, 3, Q(2, 3), Random(1)),
        lambda: hybrid_step(("X", "Y"), [(2,)], substitution, 2, 3, Q(2, 3), Random(1)),
    ]:
        try:
            call()
        except ValueError:
            pass
        else:
            raise AssertionError("An invalid profile, cut or path should raise ValueError")


if __name__ == "__main__":
    for words in (("XY", "X", "Y"), ("X", "Y", "X", "Y"), ("", "YX", "Y")):
        check_fibers(words)
    check_invalid_inputs()
    print("PASS: independent profile support, exact mixed detailed balance and invalid-input checks")
