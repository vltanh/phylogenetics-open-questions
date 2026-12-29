"""Generator decorations for positive dense triplets.

The side count bounds a prefix search. A path of interchangeable labels
can be shortened before the search and restored directly on an arc.
"""

from functools import lru_cache
from itertools import combinations, product


def cell(a, b, c):
    return tuple(sorted((a, b, c)))


def outside_equal(table, x, y, rest):
    """External requests agree after replacing x by y."""
    for u, v in combinations(rest, 2):
        p, q = table[cell(x, u, v)], table[cell(y, u, v)]
        if (x in p) != (y in q) or (u in p) != (u in q) or (v in p) != (v in q):
            return False
    return True


def paths(table, labels, ordinary):
    """Ordered paths of outside twins among mandatory singleton exits."""
    labels = frozenset(labels)
    if len(labels) < 4:
        return [[x] for x in sorted(ordinary)]
    nxt, prv = {}, {}
    for x, y in combinations(sorted(ordinary), 2):
        pairs = [table[cell(x, y, z)] for z in labels - {x, y}]
        if any(x in p for p in pairs) and any(y in p for p in pairs):
            continue
        if not outside_equal(table, x, y, labels - {x, y}):
            continue
        if any(y in p for p in pairs):
            x, y = y, x
        assert x not in nxt and y not in prv
        nxt[x], prv[y] = y, x
    answer = []
    for v in sorted(set(ordinary) - prv.keys()):
        row = [v]
        while v in nxt:
            v = nxt[v]
            row.append(v)
        answer.append(row)
    assert sum(map(len, answer)) == len(ordinary)
    return answer


def canonical(rows):
    """Least breadth-first encoding over all sibling orderings."""
    switches = [
        i for i, pair in enumerate(rows) if len(pair) == 2 and pair[0] != pair[1]
    ]

    def encode(reverse):
        q = [0]
        ix = {0: 0}
        result = []
        for u in q:
            row = rows[u]
            for x in row[::-1] if u in reverse else row:
                if x not in ix:
                    ix[x] = len(q)
                    q.append(x)
            result.append(tuple(sorted(ix[x] for x in row)))
        return tuple(result)

    return min(
        encode({i for i, x in zip(switches, flags) if x})
        for flags in product([False, True], repeat=len(switches))
    )


def bridgeless(rows):
    """An arc in a parallel pair has its own identity."""
    edges = [(i, j) for i, row in enumerate(rows) for j in row]
    for q, (_, y) in enumerate(edges):
        seen = {edges[q][0]}
        while True:
            before = len(seen)
            for h, (a, b) in enumerate(edges):
                if h != q and (a in seen or b in seen):
                    seen.update((a, b))
            if y in seen:
                break
            if len(seen) == before:
                return False
    return True


@lru_cache(None)
def generators(rank):
    """All binary top blocks with exactly rank hybrids, before leaf attachment."""
    found = {}

    def add(rows, slots, splits, passes, sinks, previous):
        if not slots:
            if splits == passes == sinks == 0 and bridgeless(rows):
                found.setdefault(canonical(rows), tuple(rows))
            return

        def extend(incoming, kind, rem, outgoing):
            key = (max(incoming), incoming, kind)
            if key < previous:
                return
            new = list(rows)
            avail = list(slots)
            node = len(rows)
            for p in incoming:
                avail.remove(p)
                new[p] += (node,)
            new.append(())
            add(new, tuple(avail + [node] * outgoing), *rem, key)

        if splits:
            for p in sorted(set(slots)):
                extend((p,), 0, (splits - 1, passes, sinks), 2)
        for p, q in sorted(set(combinations(slots, 2))):
            if passes:
                extend((p, q), 1, (splits, passes - 1, sinks), 1)
            if sinks:
                extend((p, q), 2, (splits, passes, sinks - 1), 0)

    for h in range(1, rank + 1):
        add([()], (0, 0), rank + h - 2, rank - h, h, (-1, (), 0))
    return tuple(found.values())


def materialize(rows, decorations):
    """Use the given port numbers and return a bottom-up vertex list."""
    n = sum(len(path) for path in decorations)
    built = []
    nodes = {}
    first = []
    s = 0
    for children in rows:
        first.append(s)
        s += len(children)
    sink = {x: s + j for j, x in enumerate(i for i, g in enumerate(rows) if not g)}

    def make(children):
        v = n + len(built)
        built.append(tuple(children))
        return v

    for u in range(len(rows) - 1, -1, -1):
        links = []
        for i, v in enumerate(rows[u], first[u]):
            w = nodes[v]
            for x in reversed(decorations[i]):
                w = make((x, w))
            links.append(w)
        if not links:
            links = decorations[sink[u]]
        nodes[u] = make(links)
    return tuple(built)


def profile(m, rows):
    parents = {m + i: [] for i, row in enumerate(rows) if len(row) == 1}
    for u, row in enumerate(rows, m):
        for x in row:
            if x in parents:
                parents[x].append(u)
    clusters = set()
    for selection in product(*parents.values()):
        keep = dict(zip(parents, selection))
        below = [1 << i for i in range(m)]
        for u, row in enumerate(rows, m):
            below.append(sum(below[x] for x in row if keep.get(x, u) == u))
        clusters.update(below[m:])
    result = set()
    for mask in clusters:
        inside = [x for x in range(m) if (mask >> x) & 1]
        outside = set(range(m)) - set(inside)
        result.update((a, b, c) for a, b in combinations(inside, 2) for c in outside)
    return frozenset(result)


@lru_cache(maxsize=128)
def masks(rows):
    """Outgroup bit masks on side triples in side and position order."""
    arcs = sum(map(len, rows))
    sinks = sum(not r for r in rows)
    ports = [list(range(3 * x, 3 * x + 3)) for x in range(arcs)]
    ports += [[3 * arcs + x] for x in range(sinks)]
    table = {}
    which = {v: i for i, vs in enumerate(ports) for v in vs}
    for x, y, z in profile(3 * arcs + sinks, materialize(rows, ports)):
        key = tuple(which[u] for u in sorted((x, y, z)))
        table[key] = table.get(key, 0) | (1 << ((x < z) + (y < z)))
    return table


def conflict_order(labels, table):
    """Try observations with the most mandatory resolutions early."""
    score = dict.fromkeys(labels, 0)
    for tri, values in table.items():
        for x in tri:
            score[x] += len(values) - 1
    return sorted(labels, key=lambda x: (-score[x], x))


def fit(rows, labels, table):
    """Check each observation as soon as all its labels have positions."""
    arcs = sum(map(len, rows))
    sinks = sum(not r for r in rows)
    m = len(labels)
    parallels = []
    i = 0
    for row in rows:
        if len(row) == 2 and row[0] == row[1]:
            parallels.append(i)
        i += len(row)
    if sinks + len(parallels) > m:
        return None
    allowed = masks(rows)
    labels = conflict_order(labels, table)
    requests = []
    for j, z in enumerate(labels):
        pair_checks = []
        for x, y in combinations(labels[:j], 2):
            values = table[cell(x, y, z)]
            pair_checks.append((x, y, values))
        requests.append(sorted(pair_checks, key=lambda t: -len(t[2])))
    pos = {}
    words = [[] for _ in range(arcs + sinks)]

    def can_extend(j, z, side, at):
        p = (side, 2 * at - 1)
        for x, y, values in requests[j]:
            a, b = pos[x], pos[y]
            if b < a:
                a, b, x, y = b, a, y, x
            if p < a:
                ids = (side, a[0], b[0])
                target = (z in values) + 2 * (x in values) + 4 * (y in values)
            elif p < b:
                ids = (a[0], side, b[0])
                target = (x in values) + 2 * (z in values) + 4 * (y in values)
            else:
                ids = (a[0], b[0], side)
                target = (x in values) + 2 * (y in values) + 4 * (z in values)
            if target & ~allowed[ids]:
                return False
        return True

    def update(side):
        for i, x in enumerate(words[side]):
            pos[x] = (side, 2 * i)

    def visit(j, needed):
        if j == m:
            return needed == 0
        z = labels[j]
        for s, word in enumerate(words):
            if s >= arcs and word:
                continue
            gain = s >= arcs or any(
                s in (a, a + 1) and not words[a] and not words[a + 1] for a in parallels
            )
            if needed - gain > m - 1 - j:
                continue
            if s - 1 in parallels and not words[s - 1] and not word:
                continue
            for at in range(len(word) + 1):
                if not can_extend(j, z, s, at):
                    continue
                word.insert(at, z)
                update(s)
                if visit(j + 1, needed - gain):
                    return True
                word.pop(at)
                update(s)
        return False

    return words if visit(0, sinks + len(parallels)) else None


def restore(words, original, bound):
    """Expand each truncated path in place, respecting its observation order."""
    for chain in original:
        if len(chain) <= bound:
            continue
        index = {x: s for s, word in enumerate(words) for x in word}
        first = {}
        for x in chain[: bound - 1]:
            s = index[x]
            if s in first:
                j = first[s]
                after = words[s].index(chain[j]) + 1
                assert after <= words[s].index(x)
                break
            first[s] = len(first)
        else:
            raise AssertionError("too many occupied sides")
        gap = len(chain) - bound
        old = dict(zip(chain[j + 1 : bound], chain[j + 1 + gap :]))
        for word in words:
            word[:] = [old.get(x, x) for x in word]
        words[s][after:after] = chain[j + 1 : j + 1 + gap]


def decorate(labels, table, chains, cap):
    """Exact top-block search with the chain reduction."""
    if len(labels) == 2:
        return ((0, 1),)
    for r in range(1, cap + 1):
        bound = 5 * r
        removed = {x for c in chains for x in c[bound:]}
        small = [x for x in labels if x not in removed]
        short = {
            tri: value for tri, value in table.items() if not removed.intersection(tri)
        }
        for shape in generators(r):
            ans = fit(shape, small, short)
            if ans is not None:
                restore(ans, chains, bound)
                return materialize(shape, ans)
    return None
