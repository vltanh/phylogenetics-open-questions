"""Exact search on two words whose arcs form matchings. Positions are zero-based."""
from dataclasses import dataclass
from functools import lru_cache
from itertools import product


@dataclass(frozen=True)
class Word:
    letters: tuple
    arcs: tuple

    def restrict(self, positions):
        positions = tuple(positions)
        rank = {p: i for i, p in enumerate(positions)}
        return Word(tuple(self.letters[i] for i in positions),
                    tuple((rank[i], rank[j]) for i, j in self.arcs if i in rank and j in rank))

    def drop(self, *deleted):
        return self.restrict(i for i in range(len(self.letters)) if i not in deleted)

    def mate(self):
        return {p: q for a, b in self.arcs for p, q in ((a, b), (b, a))}


def crossing(word):
    mate = word.mate()
    stack = []
    for i in range(len(word.letters)):
        if i not in mate:
            continue
        j = mate[i]
        if i < j:
            stack.append(i)
        elif stack[-1] == j:
            stack.pop()
        else:
            top = stack[-1]
            return j, top, i, mate[top]
    return ()


@lru_cache(maxsize=8192)
def nested_cost(a, b, budget):
    """Simple budgeted nested solver. Return the minimum total deletions, capped at budget+1."""
    failure = budget + 1
    n, m = len(a.letters), len(b.letters)
    if abs(n - m) > budget:
        return failure
    if a == b:
        return 0
    if budget == 0 or not n or not m:
        return min(failure, n + m)
    i, j = a.mate().get(0), b.mate().get(0)
    if a.letters[0] == b.letters[0]:
        if i is None and j is None:
            return nested_cost(a.drop(0), b.drop(0), budget)
        if i is not None and j is not None and a.letters[i] == b.letters[j]:
            inner = (a.restrict(range(1, i)), b.restrict(range(1, j)))
            outer = (a.restrict(range(i + 1, n)), b.restrict(range(j + 1, m)))
            if inner[0] == inner[1]:
                return nested_cost(*outer, budget)
            if outer[0] == outer[1]:
                return nested_cost(*inner, budget)
    costs = [1 + nested_cost(a.drop(0), b, budget - 1),
             1 + nested_cost(a, b.drop(0), budget - 1)]
    if a.letters[0] == b.letters[0]:
        lost = int(i is not None) + int(j is not None)
        if lost <= budget:
            costs.append(lost + nested_cost(a.drop(0, i), b.drop(0, j), budget - lost))
        if i is not None and j is not None and a.letters[i] == b.letters[j]:
            costs.append(nested_cost(*inner, budget - 1) + nested_cost(*outer, budget - 1))
    return min(failure, *costs)


def mixed(a, b, ka, kb):
    """b must be nested. Budgets are upper bounds for individual input words."""
    ell = max(0, len(a.letters) - ka, len(b.letters) - kb)
    if ell > min(len(a.letters), len(b.letters)):
        return False
    if not (ends := crossing(a)):
        limit = len(a.letters) + len(b.letters) - 2 * ell
        return nested_cost(a, b, limit) <= limit
    return ka > 0 and any(mixed(a.drop(i), b, ka - 1, kb) for i in ends)


def minimum_cover(word):
    """Complement of a maximum nested submatching, by interval DP."""
    mates = word.mate()

    @lru_cache(None)
    def count(i, j):
        if i >= j:
            return 0
        p = mates.get(i, -1)
        skip = count(i + 1, j)
        if i < p <= j:
            return max(skip, 1 + count(i + 1, p - 1) + count(p + 1, j))
        return skip

    keep = set()

    def trace(i, j):
        while i < j:
            p = mates.get(i, -1)
            if i < p <= j and count(i, j) > count(i + 1, j):
                keep.add((i, p))
                trace(i + 1, p - 1)
                i = p + 1
            else:
                i += 1

    trace(0, len(word.letters) - 1)
    return [arc for arc in word.arcs if arc not in keep]


def pin(word, removed, pins, copies):
    """Replace each marked endpoint by a private arc-free run, then renumber surviving arcs."""
    letters, index = [], {}
    for i, x in enumerate(word.letters):
        if i in removed:
            continue
        index[i] = len(letters)
        if i in pins:
            letters.extend([(1, pins[i])] * copies)
        else:
            letters.append((0, x))
    arcs = tuple((index[i], index[j]) for i, j in word.arcs
                 if i in index and j in index and i not in pins and j not in pins)
    return Word(tuple(letters), arcs)


def near_nested(a, b, ka, kb):
    cover = minimum_cover(b)
    if not cover:
        return mixed(a, b, ka, kb)
    mate = a.mate()
    choices = []
    for left, right in cover:
        options = [('drop', left), ('drop', right)]
        for i in range(max(0, left - kb), min(len(a.letters), left + ka + 1)):
            j = mate.get(i, -1)
            if i < j and right - kb <= j <= right + ka and (
                    a.letters[i], a.letters[j]) == (b.letters[left], b.letters[right]):
                options.append(('match', (i, left), (j, right)))
        choices.append(options)
    for selection in product(*choices):
        removed = {c[1] for c in selection if c[0] == 'drop'}
        if len(removed) > kb:
            continue
        pairs = sorted(p for c in selection if c[0] == 'match' for p in c[1:])
        if any(u >= v or x >= y for (u, x), (v, y) in zip(pairs, pairs[1:])):
            continue
        copies = ka + kb + 1
        left = pin(a, (), dict(pairs), copies)
        right = pin(b, removed, {j: j for _, j in pairs}, copies)
        if mixed(left, right, ka, kb - len(removed)):
            return True
    return False
