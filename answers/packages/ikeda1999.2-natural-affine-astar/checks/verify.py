"""Independent enumeration for profile A*, suffix bounds, and dominance."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, groupby
from json import dumps
from random import Random

from solver import Costs, Problem, solve


@lru_cache(maxsize=None)
def schedules(remaining):
    if not any(remaining):
        return ((),)
    output = []
    for move in range(1, 1 << len(remaining)):
        taken = tuple((move >> i) & 1 for i in range(len(remaining)))
        if all(x >= t for x, t in zip(remaining, taken)):
            smaller = tuple(x - t for x, t in zip(remaining, taken))
            output.extend((move, *tail) for tail in schedules(smaller))
    return tuple(output)


def materialize(groups, path):
    rows = [[[] for _ in group] for group in groups]
    indices = [0] * len(groups)
    for move in path:
        for g, group in enumerate(groups):
            for output, profile_row in zip(rows[g], group):
                output.append(profile_row[indices[g]] if move & (1 << g) else "-")
            if move & (1 << g):
                indices[g] += 1
    return [["".join(row) for row in group] for group in rows]


def objective(groups, path, costs, weights):
    rows = materialize(groups, path)
    total = 0
    for g, h in combinations(range(len(groups)), 2):
        for i, left in enumerate(rows[g]):
            for j, right in enumerate(rows[h]):
                pair = [(a, b) for a, b in zip(left, right) if a != "-" or b != "-"]
                letters = sum(costs.match if a == b else costs.mismatch
                              for a, b in pair if a != "-" and b != "-")
                gaps = sum(costs.opening + sum(1 for _ in run) * costs.extension
                           for mode, run in groupby(pair, key=lambda cell: (cell[0] == "-", cell[1] == "-"))
                           if any(mode))
                total += weights.get((g, i, h, j), 1) * (letters + gaps)
    return total


def maximum_independent_margin(problem, state, other):
    trial = problem.row_times(state)
    rival = problem.row_times(other)
    total = 0
    for (g, h), pairs in problem.group_pairs.items():
        for i, j, weight in pairs:
            a, b = trial[g][i], trial[h][j]
            c, d = rival[g][i], rival[h][j]
            if (c > d and not a > b) or (c < d and not a < b):
                total += weight * problem.costs.opening
    return total


def random_fixture(random, count):
    groups = []
    for _ in range(count):
        height = random.randint(1, 3)
        columns = []
        for _ in range(random.randint(0, 2)):
            column = tuple(random.choice("AB--") for _ in range(height))
            if not all(x == "-" for x in column):
                columns.append(column)
        groups.append(tuple("".join(column[row] for column in columns) for row in range(height)))
    return tuple(groups)


def audit_problem(groups, costs, weights, counters):
    problem = Problem(groups, costs, weights)
    position = problem.target
    all_paths = schedules(position)
    optimum = min(objective(groups, path, costs, weights) for path in all_paths)
    counters["exhaustive_complete_paths"] += len(all_paths)
    for heuristic in ("linear", "sequence", "group"):
        for dominance in (False, True):
            score, path, _ = solve(problem, heuristic, dominance)
            assert score == optimum == objective(groups, path, costs, weights)
            assert problem.alignment(path) == materialize(groups, path)
            counters["astar_comparisons"] += 1

    sequence, group = problem.sequence_bound(), problem.group_bound()
    prefixes = defaultdict(dict)
    position_stack = [(problem.start, (), 0)]
    visited = set()
    while position_stack:
        state, prefix, value = position_stack.pop()
        if state in visited:
            continue
        visited.add(state)
        coordinate, history = state
        prefixes[coordinate][history] = prefix
        remaining = tuple(x - y for x, y in zip(position, coordinate))
        suffix = schedules(remaining)
        true = min(objective(groups, prefix + p, costs, weights) - value for p in suffix)
        assert sequence(state) <= group(state) <= true
        if len(groups) == 2:
            assert group(state) == true
        counters["suffix_bound_checks"] += 1
        for move, target, charge in problem.edges(state):
            shortened = prefix + (move,)
            assert objective(groups, shortened, costs, weights) == value + charge
            assert sequence(state) <= charge + sequence(target)
            assert group(state) <= charge + group(target)
            position_stack.append((target, shortened, value + charge))
            counters["transition_checks"] += 1

    for coordinate, histories in prefixes.items():
        live_counts = tuple(len(p.live[x]) for p, x in zip(problem.profiles, coordinate))
        assert set(histories) == set(schedules(live_counts))
        counters["history_space_checks"] += 1
        remaining = tuple(x - y for x, y in zip(position, coordinate))
        suffix = schedules(remaining)
        if len(histories) * len(suffix) > 180:
            continue
        suffix_scores = {
            history: tuple(objective(groups, path + ext, costs, weights) -
                           objective(groups, path, costs, weights) for ext in suffix)
            for history, path in histories.items()
        }
        for trial, rival in combinations(histories, 2):
            for first, second in ((trial, rival), (rival, trial)):
                true = max(a - b for a, b in zip(suffix_scores[first], suffix_scores[second]))
                margin = problem.dominance_margin(coordinate, first, second)
                independent = maximum_independent_margin(problem, (coordinate, first), (coordinate, second))
                assert true <= margin <= independent
                if len(groups) == 2:
                    assert margin == true
                counters["dominance_margin_checks"] += 1
                if margin < independent:
                    counters["strict_dominance_margin_checks"] += 1


def replay():
    random = Random(199902)
    counters = defaultdict(int)
    for _ in range(132):
        k = random.choice((2, 2, 2, 3, 3, 4))
        groups = random_fixture(random, k)
        weights = {
            (g, i, h, j): random.randint(0, 3)
            for g, h in combinations(range(k), 2)
            for i in range(len(groups[g]))
            for j in range(len(groups[h]))
        }
        costs = Costs(-random.randrange(6), random.randrange(-2, 6), random.randrange(4), random.randrange(6))
        audit_problem(groups, costs, weights, counters)

    example = (("A-A", "-A-"), ("AAA",), ("AC", "-C"))
    audit_problem(example, Costs(), {}, counters)
    problem = Problem(example)
    fixture = {heuristic + (" with dominance" if dominance else ""): solve(problem, heuristic, dominance)[2]
               for heuristic in ("linear", "sequence", "group") for dominance in (False, True)}
    optimum, path, _ = solve(problem, "group", True)
    assert optimum == 69 and fixture["linear"]["expanded"] == 142 and fixture["group"]["expanded"] == 3
    assert counters["strict_dominance_margin_checks"] > 0
    return {"fixtures": 133, **counters, "focus_case": {"optimum": optimum, "profiles": problem.alignment(path),
                                                         "search_counters": fixture}}


if __name__ == "__main__":
    print(dumps(replay(), indent=2))
