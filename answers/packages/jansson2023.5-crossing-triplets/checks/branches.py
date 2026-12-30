"""Weighted profile from internal branching and offline intersection queries."""

from triplets import pair

ZERO = (0, 0, 0)


def plus(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def minus(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def third(moment):
    x, y, z = moment
    six = x * x * x - 3 * x * y + 2 * z
    return six // 6 if isinstance(six, int) else six / 6


def pairs(moment):
    return pair(moment[:2])


def repeated(total, part):
    return third(part) + pairs(part) * (total[0] - part[0])


def joint(total, a, b, overlap):
    x = overlap[0]
    return repeated(total, overlap) + x * (a[0] - x) * (b[0] - x)


def cells(total, a, b, overlap):
    strip = total[0] - a[0] - b[0] + overlap[0]
    fans = (
        third(total)
        - repeated(total, a)
        - repeated(total, b)
        + joint(total, a, b, overlap)
    )
    return pairs(overlap) * strip, fans


def levels(tree):
    return [tuple(c for c in group if c >= tree.n) for group in tree.children]


def row(t, u, s, powers):
    """Intersection moments of the clade u of t with all clades of s."""
    moments = [powers[i] if t.below(i, u) else ZERO for i in range(t.n)]
    for children in s.children[s.n :]:
        total = ZERO
        for child in children:
            total = plus(total, moments[child])
        moments.append(total)
    return moments


def branching_rows(t, s, left, right, powers, skip_branch):
    """Visit all cells anchored at a branching internal vertex of t."""
    same = fans = 0
    columns = [
        q for q in range(s.n, s.root + 1) if not skip_branch or len(right[q]) <= 1
    ]
    for p in range(t.n, t.root + 1):
        if len(left[p]) <= 1:
            continue
        total = row(t, p, s, powers)
        for q in columns:
            fans += third(total[q])
            for v in right[q]:
                fans -= repeated(total[q], total[v])
        for u in left[p]:
            part = row(t, u, s, powers)
            for q in columns:
                fans -= repeated(total[q], part[q])
                for v in right[q]:
                    fans += joint(total[q], part[q], total[v], part[v])
                    same += pairs(part[v]) * (
                        total[q][0] - part[q][0] - total[v][0] + part[v][0]
                    )
    return same, fans


def occupied(t, s, left, right):
    """Emit each nonbranching parent pair of a leaf once."""
    if t.n == 1:
        return
    buckets = [[] for _ in left]
    marks = [-1] * len(right)
    for leaf in range(t.n):
        p, q = t.parent[leaf], s.parent[leaf]
        if len(left[p]) <= 1 and len(right[q]) <= 1:
            buckets[p].append(q)
    for p, entries in enumerate(buckets):
        for q in entries:
            if marks[q] != p:
                yield p, q
                marks[q] = p


def leaf_order(t):
    order = [0] * t.n
    for taxon in range(t.n):
        order[t.left[taxon]] = taxon
    return order


def monotone_partition(order, ranks, cap):
    """Greedy increasing subsequences with last ranks in decreasing order."""
    tracks = []
    for leaf in order:
        for track in tracks:
            if ranks[track[-1]] < ranks[leaf]:
                track.append(leaf)
                break
        else:
            if len(tracks) >= cap:
                return None
            tracks.append([leaf])
    return tracks


def cut_counts(n, track, ranks):
    values = [0] * (n + 1)
    for x in track:
        values[ranks[x] + 1] = 1
    for j in range(n):
        values[j + 1] += values[j]
    return values


def track_rectangles(t, s, queries, powers, tracks):
    """Sum prefix differences within monotone subsequences of leaf positions."""
    result = [ZERO] * len(queries)
    for track in tracks:
        cut1 = cut_counts(t.n, track, t.left)
        cut2 = cut_counts(s.n, track, s.left)
        prefix = [ZERO]
        for x in track:
            prefix.append(plus(prefix[-1], powers[x]))
        for index, (u, v) in enumerate(queries):
            low = max(cut1[t.left[u]], cut2[s.left[v]])
            high = min(cut1[t.right[u]], cut2[s.right[v]])
            if low < high:
                result[index] = plus(result[index], minus(prefix[high], prefix[low]))
    return result


def fenwick_rectangles(t, s, queries, powers):
    """Process half-open rectangles by a left-to-right Fenwick sweep."""
    events = [[] for _ in range(t.n + 1)]
    for k, (u, v) in enumerate(queries):
        events[t.right[u]].append((k, v, 1))
        events[t.left[u]].append((k, v, -1))
    fenwick = [ZERO] * (t.n + 1)
    result = [ZERO] * len(queries)

    def prefix(j):
        total = ZERO
        while j:
            total = plus(total, fenwick[j])
            j -= j & -j
        return total

    order = leaf_order(t)
    for pos, at_x in enumerate(events):
        if pos:
            leaf = order[pos - 1]
            j = s.left[leaf] + 1
            while j <= t.n:
                fenwick[j] = plus(fenwick[j], powers[leaf])
                j += j & -j
        for k, v, sign in at_x:
            value = minus(prefix(s.right[v]), prefix(s.left[v]))
            result[k] = (plus if sign > 0 else minus)(result[k], value)
    return result


def simple_cells(t, s, left, right, powers, backend, stats):
    queries = []
    records = []

    def ask(u, v):
        if u is None or v is None:
            return None
        queries.append((u, v))
        return len(queries) - 1

    for p, q in occupied(t, s, left, right):
        u = left[p][0] if left[p] else None
        v = right[q][0] if right[q] else None
        records.append((ask(p, q), ask(u, q), ask(p, v), ask(u, v)))
    ranks = s.left
    cap = t.n if backend == "tracks" else t.n.bit_length()
    tracks = (
        None if backend == "fenwick" else monotone_partition(leaf_order(t), ranks, cap)
    )
    if tracks is not None:
        answers = track_rectangles(t, s, queries, powers, tracks)
    else:
        answers = fenwick_rectangles(t, s, queries, powers)
    if stats is not None:
        stats.update(
            cells=len(records),
            requests=len(queries),
            tracks=len(tracks) if tracks is not None else None,
        )
    same = fans = 0
    for record in records:
        equal, unresolved = cells(
            *(answers[i] if i is not None else ZERO for i in record)
        )
        same += equal
        fans += unresolved
    return same, fans


def branch_profile(first, second, weights=None, backend="auto", stats=None):
    """Return the weighted profile. Choose auto, tracks or fenwick for the rectangle batch."""
    n = first.n
    if second.n != n or (weights is not None and len(weights) != n):
        raise ValueError("Both trees and weights require the same labels.")
    if backend not in {"auto", "fenwick", "tracks"}:
        raise ValueError("Unknown rectangle backend.")
    if weights is None:
        weights = [1] * n
    powers = [(w, w * w, w * w * w) for w in weights]
    left, right = levels(first), levels(second)
    a, f = branching_rows(first, second, left, right, powers, False)
    b, g = branching_rows(second, first, right, left, powers, True)
    c, h = simple_cells(first, second, left, right, powers, backend, stats)
    same, fans = a + b + c, f + g + h

    def resolved(t):
        moments = t.moments(weights)
        return sum(
            pair(moments[x]) * (moments[t.parent[x]][0] - moments[x][0])
            for x in range(n, t.root)
        )

    t, s = resolved(first), resolved(second)
    whole = ZERO
    for w in powers:
        whole = plus(whole, w)
    conflict = t + s - same - third(whole) + fans
    return same, conflict, t - same - conflict, s - same - conflict, fans
