"""Seeded global Pair-HMM Viterbi with a first-exit certificate."""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from heapq import heappop, heappush


@dataclass(frozen=True)
class Transition:
    target: str
    move: str
    probability: Fraction


@dataclass
class PairHMM:
    outgoing: dict
    end: dict
    diagonal: dict
    single_x: dict
    single_y: dict
    start: str = "S"

    def emission(self, move, x, y, i, j):
        if move == "M":
            return self.diagonal[x[i], y[j]]
        if move == "X":
            return self.single_x[x[i]]
        return self.single_y[y[j]]

    def caps(self):
        transition = defaultdict(Fraction)
        for edges in self.outgoing.values():
            for edge in edges:
                transition[edge.move] = max(transition[edge.move], edge.probability)
        same = max((v for (x, y), v in self.diagonal.items() if x == y), default=0)
        diff = max((v for (x, y), v in self.diagonal.items() if x != y), default=0)
        return (
            max(same, diff) * transition["M"],
            diff * transition["M"],
            max(self.single_x.values()) * transition["X"],
            max(self.single_y.values()) * transition["Y"],
            max(self.end.values()),
        )


def suffix_histograms(text, alphabet):
    remaining = Counter()
    rows = []
    for i in range(len(text), -1, -1):
        if i < len(text):
            remaining[text[i]] += 1
        rows.append(tuple(remaining[a] for a in alphabet))
    return rows[::-1]


def powers(base, largest):
    values = [Fraction(1)]
    for _ in range(largest):
        values.append(values[-1] * base)
    return values


def suffix_bound(hmm, x, y):
    """A reusable O(alphabet size) bound per suffix with rational arithmetic."""
    n, m = len(x), len(y)
    same, diff, gap_x, gap_y, end = hmm.caps()
    alphabet = sorted(set(x) | set(y))
    cx, cy = suffix_histograms(x, alphabet), suffix_histograms(y, alphabet)
    mp = powers(same, min(n, m))
    dp = powers(diff, min(n, m))
    xp, yp = powers(gap_x, n), powers(gap_y, m)

    def upper(i, j, state=None):
        a, b = n - i, m - j
        if a == b == 0 and state is not None:
            return hmm.end.get(state, 0)
        limit = min(a, b)
        equal = sum(min(u, v) for u, v in zip(cx[i], cy[j]))
        return end * max(mp[min(k, equal)] * dp[max(0, k - equal)] *
                         xp[a - k] * yp[b - k] for k in {0, equal, limit})

    return upper


def maximal_seed_anchors(x, y, k):
    """Find maximal matches seeded by a k-mer unique in each input."""
    if k < 1:
        raise ValueError("the seed length must be positive")

    def occurrences(text):
        positions = {}
        for i in range(len(text) - k + 1):
            token = text[i:i + k]
            positions[token] = None if token in positions else i
        return positions

    x_pos, y_pos = occurrences(x), occurrences(y)
    hits = sorted((i, y_pos[word]) for word, i in x_pos.items()
                  if i is not None and y_pos.get(word) is not None)
    anchors, end_on_diagonal = [], {}
    for i, j in hits:
        diagonal = i - j
        if end_on_diagonal.get(diagonal, 0) >= i + k:
            continue
        a, b = i, j
        while a and b and x[a - 1] == y[b - 1]:
            a, b = a - 1, b - 1
        c, d = i + k, j + k
        while c < len(x) and d < len(y) and x[c] == y[d]:
            c, d = c + 1, d + 1
        anchors.append((a, b, c, d))
        end_on_diagonal[diagonal] = c
    return sorted(set(anchors))


def chain_anchors(anchors):
    """Find a maximum-total-length increasing chain in O(H log H) time."""
    if not anchors:
        return ()
    anchors = sorted(set(anchors))
    ends = sorted({end_y for _, _, _, end_y in anchors})
    prefix = [(-1, -1)] * (len(ends) + 1)
    pending = []
    total, predecessor = [], []
    for index, (i, j, end_i, end_j) in enumerate(anchors):
        while pending and pending[0][0] <= i:
            _, old = heappop(pending)
            slot = bisect_left(ends, anchors[old][3]) + 1
            while slot < len(prefix):
                prefix[slot] = max(prefix[slot], (total[old], old))
                slot += slot & -slot
        best = (0, -1)
        slot = bisect_right(ends, j)
        while slot:
            best = max(best, prefix[slot])
            slot -= slot & -slot
        total.append(best[0] + end_i - i)
        predecessor.append(best[1])
        heappush(pending, (end_i, index))
    last = max(range(len(total)), key=total.__getitem__)
    chain = []
    while last != -1:
        chain.append(anchors[last])
        last = predecessor[last]
    return tuple(reversed(chain))


def path_rows(n, m, anchors):
    """Return per-row bounds for a monotone path through proposed matches."""
    base = [[m + 1, -1] for _ in range(n + 1)]

    def add(i, j):
        enter, leave = base[i]
        base[i] = [min(enter, j), max(leave, j)]

    i = j = 0
    add(i, j)
    for a, b, c, d in (*anchors, (n, m, n, m)):
        if a < i or b < j or not (a <= c <= n and b <= d <= m) or c - a != d - b:
            raise ValueError("anchors must be noncrossing diagonal segments")
        while i < a or j < b:
            i += int(i < a)
            j += int(j < b)
            add(i, j)
        while i < c:
            i, j = i + 1, j + 1
            add(i, j)
    return base


def band(base, m, radius):
    return [(max(0, low - radius), min(m, high + radius)) for low, high in base]


@dataclass
class Result:
    score: Fraction
    history: tuple
    escape: Fraction
    visited: int


def run(hmm, x, y, rows, upper=None, excluded=None):
    """Max-product DP restricted to a row band, with an optional blocked coordinate step."""
    n, m = len(x), len(y)
    start = (0, 0, hmm.start)
    values = {start: Fraction(1)}
    previous = {}
    states = dict.fromkeys((*hmm.outgoing, *hmm.end))
    escape = Fraction(0)
    best_end = (Fraction(0), None)
    visited = 0
    for i, (left, right) in enumerate(rows):
        for j in range(left, right + 1):
            visited += 1
            for state in states:
                origin = (i, j, state)
                score = values.get(origin, 0)
                if not score:
                    continue
                if i == n and j == m:
                    value = score * hmm.end.get(state, 0)
                    if value > best_end[0]:
                        best_end = value, origin
                    continue
                for edge in hmm.outgoing.get(state, ()):
                    a = i + int(edge.move != "Y")
                    b = j + int(edge.move != "X")
                    target = (a, b, edge.target)
                    if a > n or b > m or (origin[:2], target[:2]) == excluded:
                        continue
                    value = score * edge.probability * hmm.emission(edge.move, x, y, i, j)
                    if not (rows[a][0] <= b <= rows[a][1]):
                        if upper is not None:
                            escape = max(escape, value * upper(a, b, edge.target))
                    elif value > values.get(target, 0):
                        values[target] = value
                        previous[target] = origin
    score, last = best_end
    trace = []
    while last is not None:
        trace.append(last)
        last = previous.get(last)
    return Result(score, tuple(reversed(trace)), escape, visited)


def certified_viterbi(hmm, x, y, k=7):
    """Propose nested bands and return an exact score, corridor and work count."""
    n, m = len(x), len(y)
    anchors = chain_anchors(maximal_seed_anchors(x, y, k))
    base = path_rows(n, m, anchors)
    upper = suffix_bound(hmm, x, y)
    full = (n + 1) * (m + 1)
    spent, radius = 0, 0
    while True:
        rows = band(base, m, radius)
        size = sum(hi - lo + 1 for lo, hi in rows)
        if size + spent >= full:
            rows = [(0, m)] * (n + 1)
            result = run(hmm, x, y, rows)
            return result, rows, spent + result.visited
        result = run(hmm, x, y, rows, upper)
        spent += result.visited
        if result.score >= result.escape:
            return result, rows, spent
        radius = max(1, 2 * radius)


def mandatory_match(hmm, x, y, rows, optimum, i, j):
    """Certify a single M step lies on every optimum, independent of its state."""
    if optimum.score <= optimum.escape:
        return False
    excluded = ((i, j), (i + 1, j + 1))
    bypass = run(hmm, x, y, rows, excluded=excluded)
    return bypass.score < optimum.score


def extra_gap_bound(hmm, n, m, lower):
    """Largest number of paired gap characters consistent with a score >= lower."""
    same, _, gap_x, gap_y, end = hmm.caps()
    if not same or gap_x * gap_y >= same or lower <= 0:
        return min(n, m)
    most = min(n, m)
    gap_ratio = gap_x * gap_y / same
    ceiling = end * same ** most * gap_x ** max(n - m, 0) * gap_y ** max(m - n, 0)
    lo, hi = 0, most + 1
    while lo + 1 < hi:
        r = (lo + hi) // 2
        if ceiling * gap_ratio ** r >= lower:
            lo = r
        else:
            hi = r
    return lo
