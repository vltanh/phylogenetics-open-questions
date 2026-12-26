"""Enumerate feasible partitions, proposal witnesses, and small rational kernels."""

from collections import defaultdict, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb
from random import Random

from direct_homology import (
    averaged_kernel,
    canonical,
    displays,
    guided_factor,
    metropolis_step,
    propose,
)


def all_partitions(items):
    if not items:
        yield ()
        return
    for smaller in all_partitions(items[1:]):
        yield ((items[0],),) + smaller
        for i, block in enumerate(smaller):
            yield smaller[:i] + ((items[0],) + block,) + smaller[i + 1 :]


def feasible_displays(state, lengths):
    result = set()
    for order in permutations(state):
        rows = [[] for _ in lengths]
        for block in order:
            for j, position in block:
                rows[j].append(position)
        if all(row == list(range(length)) for row, length in zip(rows, lengths)):
            result.add(order)
    return result


def events(state, states, residues, cut_masks, epsilon):
    """Independent event enumeration, checking proposals by display feasibility."""
    owners = {residue: block for block in state for residue in block}
    mass = defaultdict(Fraction)
    p_anchor = Fraction(1, comb(len(residues), 2))
    for x, y in combinations(residues, 2):
        a, b = owners[x], owners[y]
        if a != b:
            proposed = canonical(
                [block for block in state if block not in (a, b)] + [a + b]
            )
            mass[proposed if proposed in states else state] += p_anchor
            continue
        rest = tuple(residue for residue in a if residue not in (x, y))
        other = [block for block in state if block != a]
        for bits in product((0, 1), repeat=len(rest)):
            left = [x]
            right = [y]
            for r, bit in zip(rest, bits):
                (left if bit else right).append(r)
            proposed = canonical(other + [left, right])
            assert proposed in states
            mass[proposed] += p_anchor * epsilon / 2 ** len(rest)
        for mask in cut_masks:
            proposed = state
            if (x[0] in mask) != (y[0] in mask):
                left = [r for r in a if r[0] in mask]
                right = [r for r in a if r[0] not in mask]
                proposed = canonical(other + [left, right])
                assert proposed in states
            mass[proposed] += p_anchor * (1 - epsilon) / len(cut_masks)
    return {target: weight for target, weight in mass.items() if weight}


def direct_tests():
    checked_h = 0
    checked_fibers = 0
    checked_moves = 0
    checked_samples = 0
    rng = Random(44217)
    max_try = 12
    for lengths in ((2, 2), (2, 2, 1), (2, 2, 2), (1, 1, 1, 1), (0, 1, 2)):
        residues = tuple((i, j) for i, size in enumerate(lengths) for j in range(size))
        masks = tuple(frozenset({i}) for i in range(len(lengths))) + tuple(
            frozenset(range(i)) for i in range(2, len(lengths))
        )
        states = {}
        for state in all_partitions(residues):
            state = canonical(state)
            if any(len({i for i, _ in block}) != len(block) for block in state):
                continue
            orderings = feasible_displays(state, lengths)
            if orderings:
                states[state] = orderings
        for state, orderings in states.items():
            count, unrank = displays(state)
            assert count == len(orderings)
            assert {unrank(rank) for rank in range(count)} == orderings
            checked_fibers += count
        weights = {state: Fraction(i + 3, 11) for i, state in enumerate(states)}
        for epsilon in (Fraction(1), Fraction(1, 3), Fraction(1, 10)):
            proposals = {
                state: events(state, states, residues, masks, epsilon) for state in states
            }
            for state, distribution in proposals.items():
                assert sum(distribution.values()) == 1
                for target, chance in distribution.items():
                    if target == state:
                        continue
                    opposite = proposals[target][state]
                    split = len(state) < len(target)
                    finer, coarser = (target, state) if split else (state, target)
                    a, b = sorted(set(finer) - set(coarser))
                    factor = guided_factor(a, b, masks, epsilon)
                    assert opposite / chance == (1 / factor if split else factor)
                    assert (opposite if split else chance) == Fraction(
                        len(a) * len(b), comb(len(residues), 2)
                    )
                    left = weights[state] * chance
                    right = weights[target] * opposite
                    assert left * min(1, right / left) == right * min(1, left / right)
                    checked_moves += 1
                for _ in range(max_try):
                    neighbor, factor = propose(state, masks, epsilon, rng)
                    assert neighbor in distribution
                    assert factor == proposals[neighbor][state] / distribution[neighbor]
                    accepted, value = metropolis_step(
                        state, weights[state], weights.__getitem__, masks, epsilon, rng
                    )
                    assert accepted in distribution or accepted == state
                    assert value == weights[accepted]
                    checked_samples += 2
            seen = {next(iter(states))}
            todo = deque(seen)
            while todo:
                for neighbor in proposals[todo.popleft()]:
                    if neighbor not in seen:
                        seen.add(neighbor)
                        todo.append(neighbor)
            assert seen == set(states)
        checked_h += len(states)
    assert displays(())[0] == 1 and displays(())[1](0) == ()
    print(f"{checked_h} feasible homology states and {checked_fibers} exact display ranks")
    print(f"{checked_moves} proposal-factor and detailed-balance identities")
    print(f"{checked_samples} draws from actual proposal and MH functions")


def linear_system(matrix, rhs):
    rows = [list(row) + [b] for row, b in zip(matrix, rhs)]
    for j in range(len(rows)):
        pivot = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = rows[j][j]
        rows[j] = [x / scale for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j:
                scale = row[j]
                rows[i] = [x - scale * y for x, y in zip(row, rows[j])]
    return tuple(row[-1] for row in rows)


def asymptotic_variance(matrix, weights, function):
    average = sum(w * f for w, f in zip(weights, function))
    f = tuple(x - average for x in function)
    n = len(f)
    inverse_input = [
        [int(i == j) - matrix[i][j] + weights[j] for j in range(n)] for i in range(n)
    ]
    h = linear_system(inverse_input, f)
    return sum(w * x * (2 * y - x) for w, x, y in zip(weights, f, h))


def projection_tests():
    stationary = (Fraction(1, 3),) * 3
    fibers = ((0, 1), (2,))
    P = (
        (Fraction(3, 4), Fraction(1, 4), Fraction(0)),
        (Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)),
        (Fraction(0), Fraction(1, 4), Fraction(3, 4)),
    )
    K = averaged_kernel(P, fibers, stationary)
    assert K == ((Fraction(7, 8), Fraction(1, 8)), (Fraction(1, 4), Fraction(3, 4)))
    assert asymptotic_variance(P, stationary, (0, 0, 1)) == Fraction(34, 27)
    assert asymptotic_variance(K, (Fraction(2, 3), Fraction(1, 3)), (0, 1)) == Fraction(
        26, 27
    )

    rng = Random(63644)
    comparisons = 0
    for _ in range(80):
        labels = (0, 0, 1, 2, 2, 2)
        fibers = tuple(tuple(i for i, block in enumerate(labels) if block == j) for j in range(3))
        weights = [rng.randrange(1, 8) for _ in fibers]
        stationary = tuple(
            Fraction(weights[j], sum(weights) * len(fibers[j])) for j in labels
        )
        marginal = tuple(Fraction(w, sum(weights)) for w in weights)
        C = [[0] * len(labels) for i in labels]
        for i, j in combinations(range(len(labels)), 2):
            C[i][j] = C[j][i] = rng.randrange(1, 8)
        scale = max(sum(row) / p for row, p in zip(C, stationary)) * 2
        P = [[x / (scale * p) for x in row] for row, p in zip(C, stationary)]
        for i, row in enumerate(P):
            row[i] = 1 - sum(row)
            assert row[i] >= Fraction(1, 2)
        K = averaged_kernel(P, fibers, stationary)
        for function in product((-1, 0, 2), repeat=3):
            source = asymptotic_variance(P, stationary, tuple(function[j] for j in labels))
            target = asymptotic_variance(K, marginal, function)
            assert target <= source
            comparisons += 1
    print(f"{comparisons} fixed-parameter asymptotic variance comparisons")


if __name__ == "__main__":
    direct_tests()
    projection_tests()
