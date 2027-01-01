"""Center String for unit insertions, deletions and substitutions."""
from bisect import bisect_right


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


class Grid:
    def __init__(self, word, radius):
        self.w = word
        self.r = radius
        self.d = d = 4*radius + 1
        self.g = 20*d
        self.h = 100*d*d
        self.cap = 6*self.h + 4*self.g + 2*d + 2
        self.start = []
        self.spans = []
        a = 0
        while not self.spans or a < len(word):
            self.start.append(a)
            b = min(a+10*d, len(word))
            p = 0
            for q in range(1, d+1):
                stop = min(a+q, len(word))
                while stop < len(word) and word[stop] == word[stop-q]:
                    stop += 1
                if stop > b or (stop == b and p == 0):
                    b, p = stop, q
                if b == len(word) and p:
                    break
            self.spans.append((a, b, p))
            a = b

    def segment(self, i):
        return bisect_right(self.start, i)-1

    def shape(self, prev, event):
        i, op, c = event
        k = self.segment(i)
        a, b, p = self.spans[k]
        j = i if prev is None else prev[0]
        u = self.w.find(c, max(i-self.d, 0), i+self.d+1) if c is not None else -1
        offset = self.d + u - i if u >= 0 else 2*self.d + 1
        data = (i-a, b-i, p, (i-a) % p if p else i-a, offset, k-self.segment(j), i-j)
        return (op,) + tuple(min(self.cap, x) for x in data)

    def profile(self, edits):
        return tuple(self.shape(edits[j-1] if j else None, e) for j, e in enumerate(edits))

    def keys(self, tag, event):
        i, op, c = event
        keys = {(tag, 0, self.segment(i)), (tag, 1, i)}
        if op != 'D':
            keys.add((tag, 2, c))
        return keys

    def visible(self, key, row):
        _, kind, value = key
        for i, _, c in row:
            if kind == 0 and abs(value-self.segment(i)) <= 2*self.g:
                return True
            if kind == 1 and abs(value-i) <= 4*self.h:
                return True
            if kind == 2 and c == value:
                return True
        return False

    def layers(self, alphabet, required=(), profile=None):
        """Keep one predecessor per profile prefix and last event."""
        depth = self.r if profile is None else len(profile)
        state = {((), None): ()}
        for j in range(depth+1):
            if profile is None or j == depth:
                yield from state.items()
            if not state or j == depth:
                break
            need = {key for key in required if key[0] == j}
            nxt = {}
            for (prefix, prev), path in state.items():
                low = 0 if not prev else prev[0] + (prev[1] != 'I')
                for pos in range(low, len(self.w)+1):
                    options = [('I', c) for c in alphabet]
                    if pos < len(self.w):
                        options += [('D', None)] + [('P', c) for c in alphabet]
                    for op, c in options:
                        event = pos, op, c
                        if not need.issubset(self.keys(j, event)):
                            continue
                        item = self.shape(prev, event)
                        if profile is None or item == profile[j]:
                            nxt.setdefault((prefix+(item,), event), path+(event,))
            state = nxt

    def write(self, path):
        out = []
        low = 0
        for i, op, c in path:
            out.extend((self.w[low:i], c or ''))
            low = i + (op != 'I')
        return ''.join(out) + self.w[low:]

    def branch(self, alphabet, profile, words, budgets, exceptions, rows):
        todo = [frozenset()]
        seen = set()
        while todo:
            required = todo.pop()
            if required in seen:
                continue
            seen.add(required)
            path = next(self.layers(alphabet, required, profile), None)
            if path is None:
                continue
            trial = self.write(path[1])
            fail = [j for j, t in enumerate(words) if script(trial, t, budgets[j]) is None]
            if len(fail) <= exceptions:
                return trial
            if len(required) >= 3*self.r:
                continue
            # Intersect the row suggestions with keys of legal events.
            have = set().union(*(self.keys(j, e) for j, e in enumerate(path[1])))
            for j, shape in enumerate(profile):
                for kind, values in enumerate((range(len(self.start)), range(len(self.w)+1),
                                               alphabet if shape[0] != 'D' else ())):
                    for v in values:
                        k = (j, kind, v)
                        if k in have:
                            continue
                        if any(self.visible(k, rows[i]) for i in fail[:exceptions+1]):
                            todo.append(required | {k})
        return None


def search(words, budgets, exceptions=0, length=None):
    """Find a feasible center of the requested length, with optional exceptions."""
    if len(words) != len(budgets) or min((exceptions, *budgets)) < 0:
        raise ValueError('require a nonnegative budget for every occurrence')
    alphabet = sorted(set(''.join(words))) or ['a']
    if length is not None and length < 0:
        return None
    if len(words) <= exceptions:
        return alphabet[0] * (length or 0)
    radius = max(budgets)
    for anchor in words[:exceptions+1]:
        grid = Grid(anchor, radius)
        rows = [script(anchor, w, 2*radius) or [] for w in words]
        seen = set()
        for (profile, _), edits in grid.layers(alphabet):
            if profile in seen:
                continue
            seen.add(profile)
            if length is not None and len(grid.write(edits)) != length:
                continue
            x = grid.branch(alphabet, profile, words, budgets, exceptions, rows)
            if x is not None:
                return x
    return None
