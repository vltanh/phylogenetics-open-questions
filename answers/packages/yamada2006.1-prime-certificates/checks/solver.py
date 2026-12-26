"""Exact profile merge with natural, piecewise-affine projected gap scores."""
from collections import defaultdict

NEG = float("-inf")
MOVES = ((1, 1), (1, 0), (0, 1))
EMPTY, LEFT, RIGHT, MATCH = range(4)


def plus(x, y):
    return NEG if x == NEG or y == NEG else x + y


def event(a, b):
    return int(a != "-") + 2 * int(b != "-")


class Regimes:
    """State 0 is idle. States in each direction index the affine lines."""

    def __init__(self, lines):
        if not lines or any(slope < 0 or opening < 0 for slope, opening in lines):
            raise ValueError("At least one nonnegative gap line is required")
        self.lines = tuple(lines)
        self.r = 1 + 2 * len(lines)
        self.run_states = {
            LEFT: tuple(range(1, 1 + len(lines))),
            RIGHT: tuple(range(1 + len(lines), self.r)),
        }

    def fiber(self, scores, kind, weight=1, tracks=None):
        if kind == EMPTY:
            return scores, tracks
        if kind == MATCH:
            best = max(range(self.r), key=scores.__getitem__)
            values = [scores[best]] + [NEG] * (self.r - 1)
            return values, None if tracks is None else [tracks[best]] + [None] * (self.r - 1)
        same = self.run_states[kind]
        other = (0,) + self.run_states[RIGHT if kind == LEFT else LEFT]
        open_at = max(other, key=scores.__getitem__)
        values = [NEG] * self.r
        origins = None if tracks is None else [None] * self.r
        for j, (slope, opening) in zip(same, self.lines):
            extend = plus(scores[j], -weight * slope)
            start = plus(scores[open_at], -weight * (slope + opening))
            winner = j if extend >= start else open_at
            values[j] = max(extend, start)
            if origins is not None:
                origins[j] = tracks[winner]
        return values, origins

    def backwards(self, scores, kind):
        if kind == EMPTY:
            return scores[:]
        if kind == MATCH:
            return [scores[0]] * self.r
        same = self.run_states[kind]
        opened = max(plus(scores[j], -(slope + opening))
                     for j, (slope, opening) in zip(same, self.lines))
        values = [opened] * self.r
        for j, (slope, _) in zip(same, self.lines):
            values[j] = plus(scores[j], -slope)
        return values

    def transform(self, scores, weighted_events):
        """Apply independent pair-event factors to successive tensor axes."""
        source = list(range(len(scores)))
        stride = 1
        for kind, weight in weighted_events:
            if kind != EMPTY:
                output = [NEG] * len(scores)
                origins = [None] * len(scores)
                for block in range(0, len(scores), stride * self.r):
                    for offset in range(stride):
                        fiber = slice(block + offset, block + offset + stride * self.r, stride)
                        values, parents = self.fiber(scores[fiber], kind, weight, source[fiber])
                        output[fiber] = values
                        origins[fiber] = parents
                scores, source = output, origins
            stride *= self.r
        return scores, source


def mask_groups(rows):
    classes = defaultdict(list)
    for i, row in enumerate(rows):
        classes[tuple(char != "-" for char in row)].append(i)
    return classes


def prefixes(row):
    counts = [0]
    for char in row:
        counts.append(counts[-1] + (char != "-"))
    return counts


class ProfilePair:
    """Two fixed profiles, nonnegative cross weights and one gap function."""

    def __init__(self, left, right, weights, lines, substitution):
        self.left, self.right = tuple(left), tuple(right)
        self.i, self.j = len(left[0]), len(right[0])
        if any(len(row) != self.i for row in left) or any(len(row) != self.j for row in right):
            raise ValueError("Every row of a profile must have its column count")
        if any(weight < 0 for row in weights for weight in row):
            raise ValueError("Cross weights must be nonnegative")
        self.weights = weights
        self.substitution = substitution
        self.machine = Regimes(lines)
        left_bins, right_bins = mask_groups(left), mask_groups(right)
        self.groups = []
        for ma, aa in left_bins.items():
            for mb, bb in right_bins.items():
                total = sum(weights[a][b] for a in aa for b in bb)
                if total:
                    self.groups.append((ma, mb, total))
        self.joint_states = self.machine.r ** len(self.groups)
        self.sub = {}

    def _substitution_at(self, i, j):
        if (i, j) not in self.sub:
            self.sub[i, j] = sum(
                self.weights[a][b] * self.substitution(row_a[i], row_b[j])
                for a, row_a in enumerate(self.left) for b, row_b in enumerate(self.right)
                if row_a[i] != "-" and row_b[j] != "-"
            )
        return self.sub[i, j]

    def moves(self, x):
        i, j = x
        return [(a, b) for a, b in MOVES if i + a <= self.i and j + b <= self.j]

    def factors(self, x, move):
        i, j = x
        a, b = move
        return [(int(a and ma[i]) + 2 * int(b and mb[j]), w)
                for ma, mb, w in self.groups]

    def diagonal_reward(self, x, move):
        return self._substitution_at(*x) if move == (1, 1) else 0


def advance(x, move):
    return x[0] + move[0], x[1] + move[1]


def exact_merge(profile, anchors=()):
    """Return exact score, one projected path, and visited coordinate count."""
    forced = {i: j for i, j in anchors}
    if len(forced) != len(anchors) or any(not (0 <= i < profile.i and 0 <= j < profile.j)
                                        for i, j in anchors):
        raise ValueError("Anchors must specify distinct valid left columns")
    ordered = sorted(forced.items())
    if any(a[1] >= b[1] for a, b in zip(ordered, ordered[1:])):
        raise ValueError("Anchors must advance on both profiles")
    columns = []
    k, low = 0, 0
    for i in range(profile.i + 1):
        if k < len(ordered) and ordered[k][0] < i:
            low = ordered[k][1] + 1
            k += 1
        high = ordered[k][1] if k < len(ordered) else profile.j
        columns.append((low, high))
    counts = profile.joint_states
    forward = {(0, 0): [0] + [NEG] * (counts - 1)}
    records = {}
    visited = 0
    for i, (low, high) in enumerate(columns):
        for j in range(low, high + 1):
            x = (i, j)
            scores = forward.get(x)
            if scores is None:
                continue
            visited += 1
            for delta in profile.moves(x):
                if delta[0] and i in forced and (delta != (1, 1) or j != forced[i]):
                    continue
                y = advance(x, delta)
                low_next, high_next = columns[y[0]]
                if not low_next <= y[1] <= high_next:
                    continue
                new, origins = profile.machine.transform(scores, profile.factors(x, delta))
                bonus = profile.diagonal_reward(x, delta)
                best = forward.setdefault(y, [NEG] * counts)
                for state, raw in enumerate(new):
                    value = plus(raw, bonus)
                    if value > best[state]:
                        best[state] = value
                        records[y, state] = x, origins[state], delta
    x = (profile.i, profile.j)
    if x not in forward:
        raise ValueError("No path through the anchors")
    final = forward[x]
    state = max(range(counts), key=final.__getitem__)
    result = final[state]
    path = []
    while x != (0, 0):
        x, state, delta = records[x, state]
        path.append(delta)
    return result, list(reversed(path)), visited


class PairEnvelope:
    """Unrestricted residue-pair best scores through coordinates and edges."""

    def __init__(self, a, b, machine, substitution):
        self.a, self.b = a, b
        self.machine = machine
        self.substitution = substitution
        r = machine.r
        self.forward = {(i, j): [NEG] * r for i in range(len(a) + 1)
                        for j in range(len(b) + 1)}
        self.forward[0, 0][0] = 0
        for x in self.forward:
            for move in self.moves(x):
                flows, _ = machine.fiber(self.forward[x], self.kind(move))
                best = self.forward[advance(x, move)]
                bonus = self.reward(x, move)
                for s, value in enumerate(flows):
                    best[s] = max(best[s], plus(value, bonus))
        self.backward = {(len(a), len(b)): [0] * r}
        for x in reversed(self.forward):
            if x in self.backward:
                continue
            best = [NEG] * r
            for move in self.moves(x):
                part = machine.backwards(self.backward[advance(x, move)], self.kind(move))
                bonus = self.reward(x, move)
                for s, value in enumerate(part):
                    best[s] = max(best[s], plus(value, bonus))
            self.backward[x] = best

    def moves(self, x):
        return [(a, b) for a, b in MOVES if x[0] + a <= len(self.a) and x[1] + b <= len(self.b)]

    @staticmethod
    def kind(move):
        return move[0] + 2 * move[1]

    def reward(self, x, move):
        return self.substitution(self.a[x[0]], self.b[x[1]]) if move == (1, 1) else 0

    def through(self, x, move):
        scores, _ = self.machine.fiber(self.forward[x], self.kind(move))
        linked = max(plus(f, b) for f, b in zip(scores, self.backward[advance(x, move)]))
        return plus(linked, self.reward(x, move))

    @property
    def optimum(self):
        return self.backward[0, 0][0]


class Certificate:
    """Pairwise relaxation bounds with common incoming and outgoing regimes."""

    def __init__(self, profile):
        self.profile = profile
        self.left = [prefixes(row) for row in profile.left]
        self.right = [prefixes(row) for row in profile.right]
        cache = {}
        self.tables = {}
        for a, row_a in enumerate(profile.left):
            for b, row_b in enumerate(profile.right):
                if not profile.weights[a][b]:
                    continue
                key = row_a.replace("-", ""), row_b.replace("-", "")
                if key not in cache:
                    cache[key] = PairEnvelope(*key, profile.machine, profile.substitution)
                self.tables[a, b] = cache[key]

    @property
    def upper(self):
        return sum(self.profile.weights[a][b] * table.optimum
                   for (a, b), table in self.tables.items())

    def edge_upper(self, x, move):
        i, j = x
        step_a, step_b = move
        result = 0
        for (a, b), table in self.tables.items():
            left, right = self.left[a], self.right[b]
            residue_x = left[i], right[j]
            residue_move = left[i + step_a] - left[i], right[j + step_b] - right[j]
            result += self.profile.weights[a][b] * table.through(residue_x, residue_move)
        return result

    def certifies(self, i, j, incumbent):
        if not (0 <= i < self.profile.i and 0 <= j < self.profile.j):
            raise ValueError("Anchor must be a valid diagonal")
        for k in range(self.profile.j + 1):
            for delta in self.profile.moves((i, k)):
                if delta[0] and (k != j or delta != (1, 1)):
                    if self.edge_upper((i, k), delta) >= incumbent:
                        return False
        return True
