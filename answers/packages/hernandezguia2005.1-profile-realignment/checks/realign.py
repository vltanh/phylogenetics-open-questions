"""Exact profile merge optimization and traceback for projected singleton gap costs."""

from collections import Counter
from fractions import Fraction
from itertools import groupby
from math import lcm


MOVES = ((1, 0), (0, 1), (1, 1))
GAP = "-"
PENDING = (1, 3)


def profile_width(rows):
    if not rows:
        raise ValueError("A profile must contain at least one row")
    width = len(rows[0])
    if any(len(row) != width for row in rows):
        raise ValueError("Profile rows must have a common width")
    if any(all(symbol == GAP for symbol in column) for column in zip(*rows)):
        raise ValueError("A profile cannot contain an all-gap column")
    return width


def project(rows, indices):
    selected = tuple(rows[i] for i in indices)
    return tuple("".join(column[r] for column in zip(*selected) if any(c != GAP for c in column))
                 for r in range(len(selected)))


def merge(first, second, path):
    a, b = profile_width(first), profile_width(second)
    i = j = 0
    columns = []
    for step in path:
        if step not in MOVES:
            raise ValueError("A merge step must consume one or both profiles")
        x, y = step
        if i + x > a or j + y > b:
            raise ValueError("A merge cannot advance past a profile")
        columns.append(tuple(row[i] if x else GAP for row in first) +
                       tuple(row[j] if y else GAP for row in second))
        i += x
        j += y
    if (i, j) != (a, b):
        raise ValueError("A merge must consume both profiles")
    return tuple("".join(column[r] for column in columns)
                 for r in range(len(first) + len(second)))


def pair_cost(first, second, substitution, gap, singleton):
    """Independent evaluation after dropping double gaps."""
    projected = [(a, b) for a, b in zip(first, second) if (a, b) != (GAP, GAP)]
    cost = sum(gap if GAP in (a, b) else substitution(a, b) for a, b in projected)
    def direction(pair):
        return 1 if pair[0] == GAP else 2 if pair[1] == GAP else 0
    return cost + singleton * sum(kind != 0 and len(list(run)) == 1
                                  for kind, run in groupby(projected, direction))


def energy(rows, substitution, gap, singleton):
    return sum(pair_cost(rows[i], rows[j], substitution, gap, singleton)
               for i in range(len(rows)) for j in range(i))


def gap_transition(state, left, right):
    if not left and not right:
        return state, False
    if left and right:
        return 0, state in PENDING
    start = 1 if left else 3
    if state == start or state == start + 1:
        return start + 1, False
    return start, state in PENDING


def accept_ratio(target_base, proposal_base, old_cost, new_cost,
                 forward_selection=Fraction(1), reverse_selection=Fraction(1)):
    if not forward_selection:
        raise ValueError("A proposed partition must have positive selection probability")
    ratio = (Fraction(target_base) / Fraction(proposal_base)) ** (new_cost - old_cost)
    return min(Fraction(1), ratio * Fraction(reverse_selection) / Fraction(forward_selection))


class MergeTable:
    """Fixed-profile table. Scores are integers and the Boltzmann base is rational."""

    def __init__(self, first, second, substitution, gap, singleton=0,
                 base=Fraction(1), method="patterns"):
        if method not in ("patterns", "history") or (method == "history" and len(first) != 1):
            raise ValueError("The two-step history method requires one row in the first profile")
        self.a, self.b = profile_width(first), profile_width(second)
        self.local_costs = {}
        self.base = Fraction(base)
        if not 0 < self.base <= 1:
            raise ValueError("The Boltzmann base must lie in (0,1]")
        self.gap = gap
        self.single = singleton
        self.substitution = substitution
        self.method = method if singleton else "additive"
        self.first_columns = [Counter(c) for c in zip(*first)]
        self.second_columns = [Counter(c) for c in zip(*second)]
        self.first_gaps = Counter({GAP: len(first)})
        self.second_gaps = Counter({GAP: len(second)})
        if self.method == "patterns":
            first_masks = Counter(tuple(c != GAP for c in row) for row in first)
            second_masks = Counter(tuple(c != GAP for c in row) for row in second)
            self.patterns = tuple((a, b, x * y) for a, x in first_masks.items()
                                  for b, y in second_masks.items())
            initial = (0,) * len(self.patterns)
        elif self.method == "history":
            self.masks = tuple(tuple(c != GAP for c in row) for row in second)
            self.prefix = []
            for mask in self.masks:
                prefix = [0]
                for bit in mask:
                    prefix.append(prefix[-1] + bit)
                self.prefix.append(tuple(prefix))
            initial = (None, None)
        else:
            initial = ()
        self.start = (0, 0, initial)
        self.table = self.build()

    def column_cost(self, i, j, x, y):
        key = (i, j, x, y)
        if key in self.local_costs:
            return self.local_costs[key]
        first = self.first_columns[i] if x else self.first_gaps
        second = self.second_columns[j] if y else self.second_gaps
        self.local_costs[key] = sum(
            n * m * (self.gap if GAP in (a, b) else self.substitution(a, b))
            for a, n in first.items() for b, m in second.items() if (a, b) != (GAP, GAP)
        )
        return self.local_costs[key]

    def history_states(self, j, history):
        latest, previous = history
        for mask, prefix in zip(self.masks, self.prefix):
            end = 0 if latest is None else latest[0]
            trailing = prefix[j] - prefix[end]
            if trailing:
                yield 3 if trailing == 1 else 4
            elif latest is None:
                yield 0
            elif latest[1] and mask[end - 1]:
                yield 0
            elif previous is None:
                yield 1
            else:
                previous_end, previous_matched = previous
                before = end - latest[1]
                same_run = prefix[before] == prefix[previous_end] and (
                    not previous_matched or not mask[previous_end - 1]
                )
                yield 2 if same_run else 1

    def options(self, state):
        i, j, history = state
        for x, y in MOVES:
            if i + x > self.a or j + y > self.b:
                continue
            step = (x, y)
            cost = self.column_cost(i, j, x, y)
            new = history
            if self.method == "patterns":
                flags = []
                for old, (left, right, count) in zip(history, self.patterns):
                    next_gap, closed = gap_transition(old, x and left[i], y and right[j])
                    flags.append(next_gap)
                    cost += self.single * count * closed
                new = tuple(flags)
            elif self.method == "history":
                for old, mask in zip(self.history_states(j, history), self.masks):
                    _, closed = gap_transition(old, x, y and mask[j])
                    cost += self.single * closed
                if x:
                    new = ((j + y, bool(y)), history[0])
            yield step, (i + x, j + y, new), cost

    def terminal_cost(self, j, history):
        if self.method == "patterns":
            return self.single * sum(p[2] for z, p in zip(history, self.patterns)
                                     if z in PENDING)
        if self.method == "history":
            return self.single * sum(z in PENDING for z in self.history_states(j, history))
        return 0

    def build(self):
        grid = [[set() for _ in range(self.b + 1)] for _ in range(self.a + 1)]
        grid[0][0].add(self.start)
        for row in grid:
            for cell in row:
                for state in cell:
                    for _, target, _ in self.options(state):
                        grid[target[0]][target[1]].add(target)
        table = {}
        for row in reversed(grid):
            for cell in reversed(row):
                for state in cell:
                    if state[:2] == (self.a, self.b):
                        score = self.terminal_cost(state[1], state[2])
                        table[state] = (self.base**score, score)
                        continue
                    paths = [(self.base**cost * table[nxt][0], cost + table[nxt][1])
                             for _, nxt, cost in self.options(state)]
                    table[state] = (sum(weight for weight, _ in paths),
                                    min(value for _, value in paths))
        return table

    @property
    def mass(self):
        return self.table[self.start][0]

    @property
    def minimum(self):
        return self.table[self.start][1]

    def path_cost(self, path):
        state = self.start
        score = 0
        for pick in path:
            chosen = next((option for option in self.options(state) if option[0] == pick), None)
            if chosen is None:
                raise ValueError("Invalid step for the current merge position")
            _, state, cost = chosen
            score += cost
        if state[:2] != (self.a, self.b):
            raise ValueError("A merge must consume both profiles")
        return score + self.terminal_cost(state[1], state[2])

    def traceback(self, rng=None):
        """With no RNG, find an exact minimum. Otherwise sample its Gibbs law."""
        state = self.start
        path = []
        while state[:2] != (self.a, self.b):
            options = list(self.options(state))
            if rng is None:
                step, state, _ = min(options, key=lambda o: o[2] + self.table[o[1]][1])
            else:
                weights = [self.base**cost * self.table[nxt][0] for _, nxt, cost in options]
                denominator = lcm(*(w.denominator for w in weights))
                integer_weights = [int(w * denominator) for w in weights]
                draw = rng.randrange(sum(integer_weights))
                for option, weight in zip(options, integer_weights):
                    if draw < weight:
                        step, state, _ = option
                        break
                    draw -= weight
            path.append(step)
        return tuple(path)


def local_neighbors(rows):
    """Small split, merge and single-coordinate gap motion on canonical columns."""
    columns = tuple(zip(*rows))
    candidates = set()

    def add(position, width, replacement):
        updated = columns[:position] + replacement + columns[position + width:]
        candidates.add(tuple("".join(col[r] for col in updated) for r in range(len(rows))))

    for j, col in enumerate(columns):
        occupied = tuple(i for i, value in enumerate(col) if value != GAP)
        if len(occupied) > 1:
            for i in occupied:
                singleton = tuple(a if r == i else GAP for r, a in enumerate(col))
                rest = tuple(a if r != i else GAP for r, a in enumerate(col))
                add(j, 1, (singleton, rest))
                add(j, 1, (rest, singleton))
        if j + 1 == len(columns):
            continue
        following = columns[j + 1]
        other = tuple(i for i, value in enumerate(following) if value != GAP)
        if min(len(occupied), len(other)) == 1 and not (set(occupied) & set(other)):
            combined = tuple(a if a != GAP else b for a, b in zip(col, following))
            add(j, 2, (combined,))
        for i, (a, b) in enumerate(zip(col, following)):
            if (a == GAP) == (b == GAP):
                continue
            first = col[:i] + (b,) + col[i+1:]
            second = following[:i] + (a,) + following[i+1:]
            if any(x != GAP for x in first) and any(x != GAP for x in second):
                add(j, 2, (first, second))
    return sorted(candidates)


def draw_probability(probability, rng):
    probability = Fraction(probability)
    return rng.randrange(probability.denominator) < probability.numerator


def hybrid_step(rows, cuts, substitution, gap, singleton, target_base, rng,
                proposal_base=None, small_probability=Fraction(1, 2), pattern_limit=1):
    """One mixed update with fixed cuts and fiber-invariant eligibility.

    The substitution cost is symmetric. Cuts are nonempty proper tuples of
    distinct row indices. Use a fixed proposal base for a tempered proposal
    with Hastings acceptance or None for a profile heat bath.
    """
    profile_width(rows)
    target_base = Fraction(target_base)
    small_probability = Fraction(small_probability)
    if not 0 < target_base <= 1 or not 0 <= small_probability <= 1:
        raise ValueError("Use a target base in (0,1] and a local probability in [0,1]")
    if proposal_base is not None:
        proposal_base = Fraction(proposal_base)
        if not 0 < proposal_base <= 1:
            raise ValueError("The proposal base must lie in (0,1]")
    if any(not 0 < len(cut) < len(rows) or len(set(cut)) != len(cut) or
           any(not 0 <= i < len(rows) for i in cut) for cut in cuts):
        raise ValueError("Each cut must contain distinct valid indices and leave both groups nonempty")
    if not cuts or draw_probability(small_probability, rng):
        capacity = sum(c != GAP for row in rows for c in row)
        padding = max(1, (3 * len(rows) + 1) * capacity)
        index = rng.randrange(padding)
        outcomes = local_neighbors(rows)
        if index >= len(outcomes):
            return rows
        proposed = outcomes[index]
        proposal_base = Fraction(1)
    else:
        left = tuple(rng.choice(cuts))
        right = tuple(i for i in range(len(rows)) if i not in left)
        if len(right) == 1:
            left, right = right, left
        first, second = project(rows, left), project(rows, right)
        if len(left) == 1:
            method = "history"
        else:
            width = len({tuple(c != GAP for c in r) for r in first})
            width *= len({tuple(c != GAP for c in r) for r in second})
            if singleton and width > pattern_limit:
                return rows
            method = "patterns"
        chosen = target_base if proposal_base is None else Fraction(proposal_base)
        table = MergeTable(first, second, substitution, gap, singleton, chosen, method)
        combined = merge(first, second, table.traceback(rng))
        output = dict(zip(left + right, combined))
        proposed = tuple(output[i] for i in range(len(rows)))
        proposal_base = chosen
    old = energy(rows, substitution, gap, singleton)
    new = energy(proposed, substitution, gap, singleton)
    alpha = accept_ratio(target_base, proposal_base, old, new)
    return proposed if draw_probability(alpha, rng) else rows
