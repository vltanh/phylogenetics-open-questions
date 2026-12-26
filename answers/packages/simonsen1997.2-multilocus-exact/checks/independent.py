"""First-resolution and moment checks using labelled locus sets and Gauss–Jordan."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def visible(state, keep):
    return tuple(sorted(tuple(sorted(set(lineage) & keep)) for lineage in state if set(lineage) & keep))


def live(state):
    counts = Counter(locus for lineage in state for locus in lineage)
    return {locus for locus, count in counts.items() if count >= 2}


def jumps(state, loci):
    for i, j in combinations(range(len(state)), 2):
        parent = tuple(sorted(set(state[i]) | set(state[j])))
        yield tuple(lineage for k, lineage in enumerate(state) if k not in {i, j}) + (parent,), None
    for i, lineage in enumerate(state):
        for cut in range(1, loci):
            left = tuple(locus for locus in lineage if locus < cut)
            right = tuple(locus for locus in lineage if cut <= locus)
            if left and right:
                yield state[:i] + state[i + 1:] + (left, right), cut - 1


def chain(n, loci, first_only):
    root = (tuple(range(loci)),) * n
    order = [root]
    rows = {}
    for s in order:
        row = Counter()
        for raw, cut in jumps(s, loci):
            post = visible(raw, live(raw))
            row[post, cut] += 1
            if post and (not first_only or live(post) == set(range(loci))) and post not in order:
                order.append(post)
        rows[s] = row
    return order, rows


def matrix_and_rhs(n, rates, *, first_only=False):
    loci = len(rates) + 1
    order, rows = chain(n, loci, first_only)
    index = {s: i for i, s in enumerate(order)}
    matrix = [[Fraction() for _ in order] for _ in order]
    ties = [Fraction() for _ in order]
    for j, s in enumerate(order):
        for (new, cut), multiplicity in rows[s].items():
            mass = multiplicity * (rates[cut] if cut is not None else 1)
            matrix[j][j] += mass
            if new in index:
                matrix[j][index[new]] -= mass
            elif not new:
                ties[j] += mass
    return order, matrix, ties


def gauss_jordan(matrix, rhs):
    aug = [list(map(Fraction, row)) + [Fraction(x)] for row, x in zip(matrix, rhs, strict=True)]
    for j in range(len(aug)):
        pivot = next(i for i in range(j, len(aug)) if aug[i][j])
        aug[j], aug[pivot] = aug[pivot], aug[j]
        factor = aug[j][j]
        aug[j] = [x / factor for x in aug[j]]
        for i, row in enumerate(aug):
            if i != j and row[j]:
                aug[i] = [x - row[j] * y for x, y in zip(row, aug[j], strict=True)]
    return [row[-1] for row in aug]


def joint_moment(n, rates, dims):
    states, matrix, _ = matrix_and_rhs(n, rates)
    masks = tuple(live(s) for s in states)
    total = Fraction()
    for chronological in permutations(dims):
        continuation = [Fraction(1)] * len(states)
        for dim in reversed(chronological):
            continuation = gauss_jordan(matrix, [v if dim in mask else 0
                                                for mask, v in zip(masks, continuation, strict=True)])
        total += continuation[0]
    return total


def pair_product_system(left, right):
    _, p, exit_p = matrix_and_rhs(2, (left,), first_only=True)
    _, q, exit_q = matrix_and_rhs(2, (right,), first_only=True)
    pairs = list(product(range(len(p)), range(len(q))))
    return (
        [[p[i][s] * (j == t) + q[j][t] * (i == s) - ((i, j) == (s, t)) for s, t in pairs] for i, j in pairs],
        [exit_p[i] * exit_q[j] for i, j in pairs],
    )


def key(state):
    return tuple(sorted(sum(1 << i for i in lineage) for lineage in state))


def check_models():
    from verify import system

    for n, rates, first in (
        (2, (0,), True),
        (2, (1,), True),
        (2, (0, 0), True),
        (2, (1, 0), True),
        (2, (0, 1), True),
        (2, (Fraction(2, 3), Fraction(5, 4)), True),
        (2, (Fraction(0), Fraction(1, 3)), True),
        (2, (Fraction(3, 2), Fraction(1, 4)), False),
        (3, (Fraction(1, 3),), False),
        (4, (Fraction(7, 11),), False),
    ):
        ours, a, ties = matrix_and_rhs(n, rates, first_only=first)
        theirs, b, exits = system(n, rates, first_only=first)
        positions = {s: i for i, s in enumerate(theirs)}
        order = [positions[key(state)] for state in ours]
        assert len(set(order)) == len(theirs) == len(ours)
        assert a == [[b[i][j] for j in order] for i in order]
        if first:
            assert ties == [exits[i][(1 << (len(rates) + 1)) - 1] for i in order]


def replay():
    check_models()
    _, a, b = matrix_and_rhs(2, (1, 1), first_only=True)
    assert gauss_jordan(a, b)[0] == Fraction(16496325, 68339656)
    s, t = pair_product_system(1, 1)
    assert gauss_jordan(s, t)[0] == Fraction(2507, 10416)
    assert joint_moment(2, (1, 1), (0, 1, 2)) == Fraction(12633862515, 5877210416)
    assert joint_moment(3, (1,), (0, 1)) - Fraction(16, 9) == Fraction(2537, 6300)


if __name__ == "__main__":
    replay()
