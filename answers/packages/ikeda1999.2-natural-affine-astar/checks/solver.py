"""Exact A* realignment of fixed profiles under projected affine gap costs."""

from argparse import ArgumentParser
from dataclasses import dataclass, replace
from heapq import heappop, heappush
from itertools import combinations, count
from json import dumps, loads
from pathlib import Path


def direction(left, right):
    """Zero when flush, one when left is later, two when right is later."""
    return 1 if left > right else 2 if right > left else 0


@dataclass(frozen=True)
class Costs:
    match: int = -2
    mismatch: int = 3
    extension: int = 1
    opening: int = 5

    def step(self, left, right, previous):
        if left == "-" and right == "-":
            return 0
        if left != "-" and right != "-":
            return self.match if left == right else self.mismatch
        current = 1 if left != "-" else 2
        return self.extension + (self.opening if current != previous else 0)


class Profile:
    def __init__(self, rows):
        self.rows = tuple(rows)
        if not self.rows or len({len(row) for row in self.rows}) != 1:
            raise ValueError("Each profile requires equally long rows")
        self.columns = tuple(zip(*self.rows))
        if any(all(c == "-" for c in col) for col in self.columns):
            raise ValueError("Remove all-gap columns from each input profile")
        last, consumed = [0] * len(self.rows), [0] * len(self.rows)
        self.last, self.live, self.consumed = [tuple(last)], [()], [tuple(consumed)]
        for position, column in enumerate(self.columns, 1):
            for row, symbol in enumerate(column):
                if symbol != "-":
                    last[row] = position
                    consumed[row] += 1
            self.last.append(tuple(last))
            self.live.append(tuple(sorted(set(last) - {0})))
            self.consumed.append(tuple(consumed))
        following = [len(self.columns) + 1] * len(self.rows)
        self.following = [tuple(following)]
        for position in range(len(self.columns), 0, -1):
            for row, symbol in enumerate(self.columns[position - 1]):
                if symbol != "-":
                    following[row] = position
            self.following.append(tuple(following))
        self.following.reverse()


@dataclass(frozen=True)
class Node:
    cost: int
    state: tuple
    parent: object = None
    move: int = 0


class Problem:
    def __init__(self, groups, costs=Costs(), weights=None):
        self.profiles = tuple(Profile(group) for group in groups)
        if len(self.profiles) < 2:
            raise ValueError("Supply at least two nonempty row groups")
        if min(costs.extension, costs.opening) < 0:
            raise ValueError("Gap costs must be nonnegative")
        self.costs = costs
        self.target = tuple(len(p.columns) for p in self.profiles)
        self.start = ((0,) * len(self.profiles), ())
        weights = {} if weights is None else weights
        self.group_pairs = {}
        for g, h in combinations(range(len(self.profiles)), 2):
            self.group_pairs[g, h] = [
                (i, j, weights.get((g, i, h, j), 1))
                for i in range(len(self.profiles[g].rows))
                for j in range(len(self.profiles[h].rows))
            ]
        if any(w < 0 for pairs in self.group_pairs.values() for _, _, w in pairs):
            raise ValueError("Pair weights must be nonnegative")

    def move_masks(self, position):
        available = sum(1 << g for g, end in enumerate(self.target) if position[g] < end)
        subset = available
        while subset:
            yield subset
            subset = (subset - 1) & available

    def time_maps(self, state):
        position, history = state
        maps = [{0: 0} for _ in position]
        active = [iter(p.live[x]) for p, x in zip(self.profiles, position)]
        for timestamp, batch in enumerate(history, 1):
            for g, keys in enumerate(active):
                if batch & (1 << g):
                    maps[g][next(keys)] = timestamp
        return maps

    def row_times(self, state):
        return tuple(
            tuple(clock[t] for t in p.last[x])
            for p, x, clock in zip(self.profiles, state[0], self.time_maps(state))
        )

    def transition(self, state, move, row_times):
        position, history = state
        taken = tuple(bool(move & (1 << g)) for g in range(len(position)))
        successor = tuple(x + take for x, take in zip(position, taken))
        columns = tuple(p.columns[x] if take else ("-",) * len(p.rows)
                        for p, x, take in zip(self.profiles, position, taken))
        cost = sum(w * self.costs.step(columns[g][i], columns[h][j],
                                      direction(row_times[g][i], row_times[h][j]))
                   for (g, h), pairs in self.group_pairs.items() for i, j, w in pairs)
        new_live = [set(p.live[x]) for p, x in zip(self.profiles, successor)]
        former_live = [iter(p.live[x]) for p, x in zip(self.profiles, position)]
        kept = []
        for batch in history:
            survivors = sum(1 << g for g, keys in enumerate(former_live)
                            if batch & (1 << g) and next(keys) in new_live[g])
            if survivors:
                kept.append(survivors)
        return (successor, (*kept, move)), cost

    def edges(self, state):
        row_times = self.row_times(state)
        for move in self.move_masks(state[0]):
            successor, cost = self.transition(state, move, row_times)
            yield move, successor, cost

    def pair_problem(self, g, h):
        weights = {(0, i, 1, j): w for i, j, w in self.group_pairs[g, h]}
        return Problem((self.profiles[g].rows, self.profiles[h].rows), self.costs, weights)

    @staticmethod
    def pair_state(state, g, h):
        position, history = state
        mapped = tuple(((batch >> g) & 1) + 2 * ((batch >> h) & 1) for batch in history)
        return (position[g], position[h]), tuple(batch for batch in mapped if batch)

    def sequence_bound(self, costs=None):
        costs = self.costs if costs is None else costs
        tables = {}
        for (g, h), pairs in self.group_pairs.items():
            for i, j, w in pairs:
                left = self.profiles[g].rows[i].replace("-", "")
                right = self.profiles[h].rows[j].replace("-", "")
                tables[g, i, h, j] = pair_table(left, right, costs)

        def evaluate(state):
            ranks = self.row_times(state)
            consumed = [p.consumed[k] for p, k in zip(self.profiles, state[0])]
            return sum(
                w * tables[g, i, h, j][consumed[g][i]][consumed[h][j]][direction(ranks[g][i], ranks[h][j])]
                for (g, h), pairs in self.group_pairs.items() for i, j, w in pairs
            )
        return evaluate

    def group_bound(self):
        tables = {(g, h): LazySuffix(self.pair_problem(g, h)) for g, h in self.group_pairs}

        def evaluate(state):
            return sum(table.lookup(self.pair_state(state, g, h)) for (g, h), table in tables.items())

        return evaluate

    def dominance_margin(self, position, trial, rival):
        """Upper bound on suffix cost of trial minus suffix cost of rival."""
        trial_times = self.row_times((position, trial))
        rival_times = self.row_times((position, rival))
        output = 0
        for (g, h), pairs in self.group_pairs.items():
            left, right = self.profiles[g], self.profiles[h]
            lhs, rhs = left.following[position[g]], right.following[position[h]]
            events = []
            for i, j, weight in pairs:
                t = direction(trial_times[g][i], trial_times[h][j])
                r = direction(rival_times[g][i], rival_times[h][j])
                if t != r and weight:
                    change_left = weight * self.costs.opening * ((r == 1) - (t == 1))
                    change_right = weight * self.costs.opening * ((r == 2) - (t == 2))
                    events.append((lhs[i], rhs[j], change_left, change_right))
            if events:
                output += first_event_max((position[g], position[h]), (self.target[g], self.target[h]), events)
        return output

    def alignment(self, path):
        result = [[[] for _ in profile.rows] for profile in self.profiles]
        position = [0] * len(self.profiles)
        for move in path:
            for g, profile in enumerate(self.profiles):
                if move & (1 << g):
                    column = profile.columns[position[g]]
                    position[g] += 1
                else:
                    column = ("-",) * len(profile.rows)
                for buffer, letter in zip(result[g], column):
                    buffer.append(letter)
        if tuple(position) != self.target:
            raise ValueError("Path did not consume all columns")
        return [["".join(row) for row in group] for group in result]


def first_event_max(start, end, events):
    """Maximize a signed sum of first-occurrence contributions."""
    x0, y0 = start
    n, m = end[0] - x0, end[1] - y0
    left_weights = [[0] * (m + 2) for _ in range(n + 2)]
    right_weights = [[0] * (m + 2) for _ in range(n + 2)]
    for a, b, left, right in events:
        left_weights[a - x0][b - y0] += left
        right_weights[a - x0][b - y0] += right
    for x in range(1, n + 2):
        for y in range(m, -1, -1):
            left_weights[x][y] += left_weights[x][y + 1]
    for x in range(n, -1, -1):
        for y in range(1, m + 2):
            right_weights[x][y] += right_weights[x + 1][y]

    suffix = [[0] * (m + 1) for _ in range(n + 1)]
    for x in range(n, -1, -1):
        for y in range(m, -1, -1):
            choices = []
            if x < n:
                choices.append(left_weights[x + 1][y + 1] + suffix[x + 1][y])
            if y < m:
                choices.append(right_weights[x + 1][y + 1] + suffix[x][y + 1])
            if x < n and y < m:
                added = left_weights[x + 1][y + 2] + right_weights[x + 2][y + 1]
                choices.append(added + suffix[x + 1][y + 1])
            suffix[x][y] = max(choices, default=0)
    return suffix[0][0]


def pair_table(left, right, costs):
    n, m = len(left), len(right)
    table = [[None] * (m + 1) for _ in range(n + 1)]
    table[n][m] = (0, 0, 0)
    for i in range(n, -1, -1):
        for j in range(m, -1, -1):
            if (i, j) == (n, m):
                continue
            options = []
            if i < n and j < m:
                options.append((left[i], right[j], table[i + 1][j + 1][0]))
            if i < n:
                options.append((left[i], "-", table[i + 1][j][1]))
            if j < m:
                options.append(("-", right[j], table[i][j + 1][2]))
            table[i][j] = tuple(min(costs.step(a, b, prev) + tail for a, b, tail in options)
                                for prev in range(3))
    return table


class LazySuffix:
    def __init__(self, problem):
        self.problem = problem
        self.values = {}

    def lookup(self, start):
        pending = [(start, None)]
        while pending:
            state, edges = pending.pop()
            if state in self.values:
                continue
            if state[0] == self.problem.target:
                self.values[state] = 0
            elif edges is None:
                edges = list(self.problem.edges(state))
                pending.append((state, edges))
                pending.extend((successor, None) for _, successor, _ in edges if successor not in self.values)
            else:
                self.values[state] = min(cost + self.values[successor] for _, successor, cost in edges)
        return self.values[start]


def solve(problem, heuristic="sequence", dominance=False):
    if heuristic == "sequence":
        estimate = problem.sequence_bound()
    elif heuristic == "group":
        estimate = problem.group_bound()
    elif heuristic == "linear":
        estimate = problem.sequence_bound(replace(problem.costs, opening=0))
    else:
        raise ValueError("Unknown heuristic")
    root = Node(0, problem.start)
    best = {root.state[0]: {root.state[1]: root}}
    serial = count()
    queue = [(estimate(root.state), 0, next(serial), root)]
    expanded, pruned = 0, 0
    while queue:
        _, _, _, node = heappop(queue)
        position, history = node.state
        if best[position].get(history) is not node:
            continue
        if position == problem.target:
            moves = []
            optimum = node.cost
            while node.parent is not None:
                moves.append(node.move)
                node = node.parent
            return optimum, tuple(reversed(moves)), {"expanded": expanded, "dominance_pruned": pruned}
        expanded += 1
        for move, state, cost in problem.edges(node.state):
            candidate = Node(node.cost + cost, state, node, move)
            next_position, next_history = state
            labels = best.setdefault(next_position, {})
            incumbent = labels.get(next_history)
            if incumbent is not None and incumbent.cost <= candidate.cost:
                continue
            if dominance:
                if any(other.cost + problem.dominance_margin(next_position, shape, next_history) <= candidate.cost
                       for shape, other in labels.items() if shape != next_history):
                    pruned += 1
                    continue
                discarded = [
                    shape for shape, other in labels.items() if shape != next_history and
                    candidate.cost + problem.dominance_margin(next_position, next_history, shape) <= other.cost
                ]
                for shape in discarded:
                    del labels[shape]
                pruned += len(discarded)
            labels[next_history] = candidate
            heappush(queue, (candidate.cost + estimate(state), -sum(next_position), next(serial), candidate))
    raise AssertionError("The alignment endpoint is reachable")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("profiles", type=Path, help="JSON nested list of gapped profile rows")
    parser.add_argument("--match", type=int, default=-2)
    parser.add_argument("--mismatch", type=int, default=3)
    parser.add_argument("--extension", type=int, default=1)
    parser.add_argument("--opening", type=int, default=5)
    parser.add_argument("--heuristic", choices=("sequence", "group", "linear"), default="sequence")
    parser.add_argument("--dominance", action="store_true")
    args = parser.parse_args()
    problem = Problem(loads(args.profiles.read_text()), Costs(args.match, args.mismatch, args.extension, args.opening))
    score, path, counters = solve(problem, args.heuristic, args.dominance)
    print(dumps({"cross_group_score": score, "profiles": problem.alignment(path), **counters}, indent=2))
