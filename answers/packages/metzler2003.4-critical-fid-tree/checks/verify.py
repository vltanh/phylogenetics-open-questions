"""Exhaustive and rational verification of FID bridges and tree proposals."""

from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from random import Random

from critical_fid import (
    MATCH,
    NNI,
    STEPS,
    draw_matching,
    edge,
    interchange,
    matching_law,
    matching_weight,
    normalizer,
    pruning_likelihood,
    transitions,
)


def enumerated_paths(n, m, matrix):
    result = defaultdict(lambda: 0)

    def extend(i, j, state, matching, mass):
        if (i, j) == (n, m):
            result[matching] += mass * matrix[state][MATCH]
            return
        for step, (di, dj) in enumerate(STEPS):
            if i + di <= n and j + dj <= m:
                h = matching + ((i, j),) if step == MATCH else matching
                extend(i + di, j + dj, step, h, mass * matrix[state][step])

    extend(0, 0, MATCH, (), 1)
    return result


def pair_checks():
    exact = 0
    draws = 0
    decimal = 0
    rng = Random(95318)
    for x, s in ((F(1, 2), F(1, 4)), (F(3, 2), F(1, 5)), (F(3), F(1, 8))):
        for gamma in (F(1), F(3, 2), F(5)):
            matrix = transitions(x, gamma, s)
            assert all(sum(row) == 1 and min(row) > 0 for row in matrix)
            for n, m in product(range(5), repeat=2):
                weights = enumerated_paths(n, m, matrix)
                assert sum(weights.values()) == normalizer(n, m, matrix)
                for match, w in weights.items():
                    rev = tuple((j, i) for i, j in match)
                    assert matching_weight(n, m, match, matrix) == w
                    assert matching_weight(m, n, rev, matrix) == w
                    exact += 1
                for _ in range(5):
                    assert draw_matching(n, m, matrix, rng) in weights
                    draws += 1

    with localcontext() as ctx:
        ctx.prec = 60
        for x in map(Decimal, ("0.03", "0.4", "2.75")):
            for gamma in map(Decimal, ("1", "2", "7.5")):
                matrix = transitions(x, gamma, (-x).exp())
                for n, m in product(range(5), repeat=2):
                    weights = enumerated_paths(n, m, matrix)
                    assert abs(sum(weights.values()) - normalizer(n, m, matrix)) < Decimal("1e-50")
                    for match, w in weights.items():
                        rev = tuple((j, i) for i, j in match)
                        assert abs(matching_weight(n, m, match, matrix) - w) < Decimal("1e-50")
                        assert abs(matching_weight(m, n, rev, matrix) - w) < Decimal("1e-50")
                        decimal += 1
    print(f"{exact} exact-rational bridge identities and {draws} sampled bridges")
    print(f"{decimal} 60-digit checks with the actual exponential transition values")


def interleaved_display(times, lengths, matchings):
    """Independent construction by inserting a new row at a time."""
    root = next(iter(lengths))
    columns = [{(root, i)} for i in range(lengths[root])]
    assigned = {root}
    pending = [root]
    while pending:
        parent = pending.pop()
        for u, v in times:
            if parent not in (u, v):
                continue
            child = v if u == parent else u
            if child in assigned:
                continue
            assigned.add(child)
            pending.append(child)
            matching = matchings[u, v]
            if parent == v:
                matching = tuple((j, i) for i, j in matching)
            child_position = 0
            for a, b in matching + ((lengths[parent], lengths[child]),):
                boundary = len(columns) if a == lengths[parent] else next(
                    i for i, col in enumerate(columns) if (parent, a) in col
                )
                new_columns = [{(child, i)} for i in range(child_position, b)]
                columns[boundary:boundary] = new_columns
                if b < lengths[child]:
                    columns[boundary + len(new_columns)].add((child, b))
                child_position = b + 1
    for v, length in lengths.items():
        assert [i for col in columns for u, i in col if u == v] == list(range(length))
    for u, v in times:
        assert tuple(
            (i, j) for col in columns for a, i in col for b, j in col
            if a == u and b == v
        ) == matchings[u, v]
    return columns


def root_probability(root, letters, times, matchings, pi, substitution):
    total = 1
    pending = [root]
    seen = {root}
    for value in letters[root]:
        total *= pi[value]
    while pending:
        parent = pending.pop()
        for u, v in times:
            if parent not in (u, v):
                continue
            child = v if parent == u else u
            if child in seen:
                continue
            seen.add(child)
            pending.append(child)
            mapping = matchings[u, v]
            if parent == v:
                mapping = tuple((j, i) for i, j in mapping)
            parent_of = {j: i for i, j in mapping}
            for j, value in enumerate(letters[child]):
                total *= (
                    substitution[u, v][letters[parent][parent_of[j]]][value]
                    if j in parent_of else pi[value]
                )
    return total


def substitution_tables(times, pi):
    return {
        e: tuple(
            tuple(stay * (i == j) + (1 - stay) * p for j, p in enumerate(pi))
            for i in range(len(pi))
        )
        for e, stay in times.items()
    }


def tree_checks():
    rng = Random(10891)
    pi = (F(1, 3), F(2, 3))
    lengths = {0: 1, 1: 2, 2: 1, 3: 1, 4: 2, 5: 1}
    old_times = {(0, 4): F(1, 2), (1, 4): F(1, 3), (4, 5): F(1, 4),
                 (2, 5): F(2, 3), (3, 5): F(3, 4)}
    scored_times = substitution_tables(old_times, pi)
    def table_at(exposure):
        return transitions(exposure, F(3), 1 / (2 + exposure))

    checks = 0
    for _ in range(30):
        matches = {
            (u, v): draw_matching(lengths[u], lengths[v], table_at(old_times[u, v]), rng)
            for u, v in old_times
        }
        interleaved_display(old_times, lengths, matches)
        observed = {v: tuple(rng.randrange(2) for i in range(lengths[v])) for v in range(4)}
        sums = []
        for root in lengths:
            weight = sum(
                root_probability(
                    root, observed | {4: assignment[:2], 5: assignment[2:]},
                    old_times, matches, pi, scored_times
                )
                for assignment in product((0, 1), repeat=3)
            )
            sums.append(weight)
            checks += 1
        assert all(
            s == pruning_likelihood(lengths, matches, pi, scored_times, observed)
            for s in sums
        )

    nni_checks = 0
    for a, b in product((0, 1), (2, 3)):
        witness = NNI(4, 5, a, b)
        changed, reverse = interchange(old_times, witness)
        assert interchange(changed, reverse) == (old_times, witness)
        assert changed[edge(5, a)] == old_times[edge(4, a)]
        assert changed[edge(4, b)] == old_times[edge(5, b)]
        old_set, new_set = set(old_times), set(changed)
        for _ in range(60):
            old = {
                (u, v): draw_matching(lengths[u], lengths[v], table_at(old_times[u, v]), rng)
                for u, v in old_set
            }
            new = old.copy()
            for e in old_set - new_set:
                new.pop(e)
            for u, v in new_set - old_set:
                new[u, v] = draw_matching(lengths[u], lengths[v], table_at(changed[u, v]), rng)
            likelihood_old = pruning_likelihood(lengths, old, pi, scored_times, observed)
            likelihood_new = pruning_likelihood(
                lengths, new, pi, substitution_tables(changed, pi), observed
            )
            product_old = product_new = q_forward = q_reverse = F(1)
            for (u, v), h in old.items():
                mass = matching_law(lengths[u], lengths[v], h, table_at(old_times[u, v]))
                product_old *= mass
                if (u, v) not in new_set:
                    q_reverse *= mass
            for (u, v), h in new.items():
                mass = matching_law(lengths[u], lengths[v], h, table_at(changed[u, v]))
                product_new *= mass
                if (u, v) not in old_set:
                    q_forward *= mass
            assert likelihood_new * product_new * q_reverse / (
                likelihood_old * product_old * q_forward
            ) == likelihood_new / likelihood_old
            nni_checks += 1
    print(f"{checks} rooted likelihood sums agreeing with forest pruning")
    print(f"{nni_checks} labelled NNI reversal and proposal-cancellation identities")


if __name__ == "__main__":
    pair_checks()
    tree_checks()
