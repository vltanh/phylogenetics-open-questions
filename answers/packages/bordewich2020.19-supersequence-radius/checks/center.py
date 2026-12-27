"""Center String for unit insertions, deletions and substitutions."""
from bisect import bisect_right
from collections import deque


def script(w, t, cap):
    """Trace one shortest alignment in the band, or return None outside it."""
    if abs(len(w) - len(t)) > cap:
        return None
    prev = {}
    trace = {}
    for i in range(len(w) + 1):
        row = {}
        for j in range(max(0, i - cap), min(len(t), i + cap) + 1):
            if i == j == 0:
                row[j] = 0
                continue
            cost, op = min((prev.get(j, cap) + 1, 'D'),
                           (row.get(j-1, cap) + 1, 'I'),
                           (prev.get(j-1, cap+1) +
                            int(bool(i and j and w[i-1] != t[j-1])), 'P'))
            if cost <= cap:
                row[j] = cost
                trace[i, j] = op
        if not row:
            return None
        prev = row
    i, j = len(w), len(t)
    if j not in prev:
        return None
    edits = []
    while i or j:
        op = trace[i, j]
        i -= op != 'I'
        j -= op != 'D'
        if op == 'P' and w[i] == t[j]:
            continue
        edits.append((i, op, None if op == 'D' else t[j]))
    return edits[::-1]


class Anchor:
    def __init__(self, w, r):
        self.w = w
        self.r = r
        self.d = 4*r + 1
        self.g = 20*self.d
        self.h = 100*self.d**2
        self.start = []
        self.spans = []
        lo = 0
        while lo < len(w) or not self.start:
            self.start.append(lo)
            best, period = lo, 0
            for p in range(1, min(self.d, len(w)-lo) + 1):
                stop = lo + p
                while stop < len(w) and w[stop] == w[stop-p]:
                    stop += 1
                if stop > best:
                    best, period = stop, p
            if best - lo < 10*self.d:
                best = min(len(w), lo + 10*self.d)
                period = 0
            self.spans.append((lo, best, period))
            lo = best

    def profile(self, events):
        data, keys = [], []
        last = seg = None
        for tag, (i, op, ch) in enumerate(events):
            j = bisect_right(self.start, i) - 1
            a, b, p = self.spans[j]
            dj = j-seg if tag and j-seg <= 4*self.g else None
            di = i-last if dj is not None and i-last <= 6*self.h else None
            mask = ()
            keys.extend([(tag, 'segment', j), (tag, 'position', i)])
            if op != 'D':
                keys.append((tag, 'letter', ch))
                mask = tuple(0 <= z < len(self.w) and self.w[z] == ch
                             for z in range(i-self.d, i+self.d+1))
            far = 3*self.h+1
            data.append((op, dj, di, min(i-a, far), min(b-i, far), p,
                         (i-a) % p if p else None, mask))
            last, seg = i, j
        return tuple(data), tuple(keys)

    def possible(self, exclusions):
        """Each query edit supplies at most one letter and one interval per kind."""
        for kind, width in [('letter', 0), ('segment', 4*self.g), ('position', 8*self.h)]:
            values = {v for _, t, v in exclusions if t == kind}
            if kind == 'letter':
                if len(values) > self.r:
                    return False
                continue
            stop, used = -1, 0
            for v in sorted(values):
                if v > stop:
                    stop, used = v + width, used + 1
            if used > self.r:
                return False
        # Segment and position keys can describe the same query edit.
        intervals = []
        for _, kind, value in exclusions:
            if kind == 'position':
                first = bisect_right(self.start, max(0, value-4*self.h)) - 1
                last = bisect_right(self.start, value+4*self.h) - 1
                intervals.append((last, first))
            elif kind == 'segment':
                intervals.append((value+2*self.g, max(0, value-2*self.g)))
        used, point = 0, -1
        for last, first in sorted(intervals):
            if first > point:
                point, used = last, used + 1
        return used <= self.r

    def sample(self, bucket):
        limit = 2*self.r**2*(4*self.g + 8*self.h + 3)
        todo = [(tuple(bucket), frozenset())]
        seen = set()
        while todo:
            words, excluded = todo.pop()
            if excluded in seen:
                continue
            seen.add(excluded)
            s = words[0]
            yield s
            if len(words) == 1 or len(excluded) == limit:
                continue
            for key in bucket[s]:
                skip = excluded | {key}
                if skip in seen or not self.possible(skip):
                    continue
                child = tuple(t for t in words if key not in bucket[t])
                if child:
                    todo.append((child, skip))


def representatives(words, r):
    if r < 0:
        raise ValueError('negative radius')
    unique = tuple(dict.fromkeys(words))
    if not unique:
        return ()
    w = unique[0]
    ctx = Anchor(w, r)
    groups = {}
    for t in unique[1:]:
        events = script(w, t, 2*r)
        if events is None:
            return (w, t)
        profile, keys = ctx.profile(events)
        groups.setdefault(profile, {})[t] = keys
    result = {w: None}
    for bucket in groups.values():
        result.update(dict.fromkeys(ctx.sample(bucket)))
    return tuple(result)


def steps(words, pos, cost, r):
    heads = [i for i, t in enumerate(words) if pos[i] < len(t)]
    for i in heads:
        if cost[i] < r:
            indices, fees = list(pos), list(cost)
            indices[i] += 1
            fees[i] += 1
            yield tuple(indices), tuple(fees), ''
    for mask in range(1, 1 << len(heads)):
        adv = {i for j, i in enumerate(heads) if mask >> j & 1}
        indices = tuple(p + (i in adv) for i, p in enumerate(pos))
        for c in dict.fromkeys(words[i][pos[i]] for i in sorted(adv)):
            fees = tuple(k + (i not in adv or words[i][pos[i]] != c)
                         for i, k in enumerate(cost))
            if max(fees) <= r:
                yield indices, fees, c


def search(words, r):
    """Return a common center as a string, or None for infeasibility."""
    words = representatives(words, r)
    if not words:
        return ''
    if any(script(words[0], t, 2*r) is None for t in words[1:]):
        return None
    if all(script(words[0], t, r) is not None for t in words[1:]):
        return words[0]
    zero = (0,) * len(words)
    init = 0, zero, zero
    prev = {init: None}
    todo = deque([init])
    lengths = tuple(map(len, words))
    while todo:
        state = todo.popleft()
        h, pos, cost = state
        if pos == lengths:
            out = []
            while state != init:
                state, c = prev[state]
                if c:
                    out.append(c)
            return ''.join(reversed(out))
        for indices, fees, c in steps(words, pos, cost, r):
            nxt = h + len(c), indices, fees
            if nxt in prev or nxt[0] > lengths[0] + r:
                continue
            remain = [n-p for n, p in zip(lengths, indices)]
            if (max(n-r+k for n, k in zip(remain, fees)) >
                    min(n+r-k for n, k in zip(remain, fees))):
                continue
            prev[nxt] = state, c
            todo.append(nxt)
    return None


def optimum(words):
    words = tuple(words)
    for r in range(max(map(len, words), default=0)+1):
        x = search(words, r)
        if x is not None:
            return r, x
    raise AssertionError('the empty center meets the length bound')
