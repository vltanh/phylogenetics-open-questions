"""Compare graph repair and one-cut repair against subset enumeration."""

from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fragment_repair import Fragment, Problem


def subsets(ids, cap):
    ids = sorted(ids)
    return (
        frozenset(choice)
        for size in range(min(cap, len(ids)) + 1)
        for choice in combinations(ids, size)
    )


def independent_consistency(problem, active):
    columns = [{p} for p in problem.vertices]
    for f in sorted(active):
        for x, y in problem.fragments[f].matches():
            left = next(group for group in columns if x in group)
            right = next(group for group in columns if y in group)
            if left is not right:
                columns.remove(right)
                left.update(right)
    col = {v: i for i, group in enumerate(columns) for v in group}
    arcs = {(col[u], col[v]) for u, v in problem.thread.items()}
    remaining = set(range(len(columns)))
    while remaining:
        minimal = remaining - {v for u, v in arcs if u in remaining}
        if not minimal:
            return False
        remaining.difference_update(minimal)
    return True


def brute(problem, active, protected, proposal, cap):
    valid = [
        problem.weight(release)
        for release in subsets(active - protected, cap)
        if independent_consistency(problem, (active - release) | proposal)
    ]
    return min(valid, default=None)


def expected_result(problem, active, protected, proposal, release, optimum):
    if optimum is None:
        assert release is None
    else:
        assert release <= active - protected
        assert independent_consistency(problem, (active - release) | proposal)
        assert problem.weight(release) == optimum


def random_problem(rng, unit_only):
    seqs = [tuple(rng.randrange(3) for _ in range(3)) for _ in range(3)]
    fragments = []
    for _ in range(8):
        i, j = rng.sample(range(3), 2)
        length = 1 if unit_only else rng.randrange(1, 4)
        x, y = (rng.randrange(4 - length) for _ in range(2))
        fragments.append(Fragment((i, x), (j, y), length, rng.randrange(6)))
    return Problem(seqs, fragments)


def greedy(problem):
    state = frozenset()
    for i in sorted(range(len(problem.fragments)),
                    key=lambda j: (-problem.fragments[j].weight, j)):
        if independent_consistency(problem, state | {i}):
            state |= {i}
    return state


def check_marks(problem, active):
    graph = problem.marked_alignment(active)
    for i, seq in enumerate(problem.sequences):
        walk = graph["threads"][i]
        assert tuple(n[1] for n in walk) == tuple(seq)
        assert all((i, p) in graph["nodes"][n] for p, n in enumerate(walk))
        assert len({n[0] for n in walk}) == len(walk)
        assert all(((i, p), (i, p + 1)) in graph["arcs"][left, right]
                   for p, (left, right) in enumerate(zip(walk, walk[1:])))
    for f, pairs in graph["direct_support"].items():
        assert f in active
        for (i, j), (k, l) in pairs:
            assert graph["threads"][i][j][0] == graph["threads"][k][l][0]


def main():
    rng = Random(1555)
    bounded_count = cut_count = fixed_points = 0
    for unit_only in (True, False):
        for _ in range(100):
            problem = random_problem(rng, unit_only)
            inventory = frozenset(range(len(problem.fragments)))
            active = greedy(problem)
            protected = frozenset(i for i in active if rng.randrange(4) == 0)
            check_marks(problem, active)
            packets = list(subsets(inventory - active, 2))[1:]
            for packet in packets:
                trial = active | packet
                assert (problem.conflict(trial) is None) == independent_consistency(problem, trial)
                cap = rng.randrange(4)
                optimum = brute(problem, active, protected, packet, cap)
                repaired = problem.bounded_repair(active, protected, packet, cap)
                expected_result(problem, active, protected, packet, repaired, optimum)
                bounded_count += 1
                if unit_only and len(packet) == 1:
                    optimum = brute(problem, active, protected, packet, len(active))
                    cut = problem.unit_repair(active, protected, packet)
                    expected_result(problem, active, protected, packet, cut, optimum)
                    cut_count += 1
            steps = list(problem.improve(active, protected, 2, 2))
            assert all(problem.weight(x) < problem.weight(y) for x, y in zip(steps, steps[1:]))
            for state in steps:
                assert protected <= state
                check_marks(problem, state)
            final = steps[-1]
            for packet in list(subsets(inventory - final, 2))[1:]:
                loss = brute(problem, final, protected, packet, 2)
                assert loss is None or loss >= problem.weight(packet)
            fixed_points += 1

    problem = Problem(("ABC", "DEFG"), [
        Fragment((0, 0), (1, 3), 1, 3),
        Fragment((0, 1), (1, 1), 1, 2),
        Fragment((0, 2), (1, 2), 1, 2),
    ])
    assert list(problem.improve(greedy(problem), (), 1, 1)) == [{0}]
    assert list(problem.improve(greedy(problem), (), 2, 1)) == [{0}, {1, 2}]

    # Pairwise compatibility is insufficient. The three fragments close an order cycle.
    triple = Problem(("AB", "CD", "EF"), [
        Fragment((0, 1), (1, 0), 1, 1),
        Fragment((1, 1), (2, 0), 1, 2),
        Fragment((2, 1), (0, 0), 1, 3),
    ])
    assert all(triple.conflict(s) is None for s in subsets({0, 1, 2}, 2))
    assert triple.conflict(frozenset({0, 1, 2})) == {0, 1, 2}
    assert triple.unit_repair(frozenset({0, 1}), frozenset(), frozenset({2})) == {0}

    # Each duplicate equality has its own support and must be paid for.
    parallel = Problem(("AB", "CD"), [
        Fragment((0, 0), (1, 1), 1, 1),
        Fragment((0, 0), (1, 1), 1, 3),
        Fragment((0, 1), (1, 0), 1, 5),
    ])
    assert parallel.bounded_repair(frozenset({0, 1}), frozenset(), frozenset({2}), 1) is None
    assert parallel.unit_repair(frozenset({0, 1}), frozenset(), frozenset({2})) == {0, 1}
    print(f"{bounded_count} bounded repairs, {cut_count} cuts, and {fixed_points} local optima passed")


if __name__ == "__main__":
    main()
