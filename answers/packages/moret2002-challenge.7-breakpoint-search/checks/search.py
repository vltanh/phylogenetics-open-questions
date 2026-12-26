"""Reference exact solver for the signed circular breakpoint objective.

The returned tree is a metric Steiner tree on orders. Taxon leaves and
binary resolutions can be attached as described in the manuscript.
"""

from itertools import combinations


def canonical(word):
    anchor = min(map(abs, word))
    if -anchor in word:
        word = tuple(-x for x in reversed(word))
    i = word.index(anchor)
    return word[i:] + word[:i]


def adjacencies(word):
    return frozenset(tuple(sorted((-a, b)))
                     for a, b in zip(word, word[1:] + word[:1]))


def condense(words):
    lifts = []
    words = [tuple(word) for word in words]
    while len(words[0]) > 1:
        common = set.intersection(*(set(adjacencies(word)) for word in words))
        if not common:
            break
        p, q = min(common)
        lifts.append((-p, q))
        words = [tuple(x for x in word if abs(x) != abs(q)) for word in words]
    return [canonical(w) for w in words], lifts


def expand(word, lifts):
    for a, b in reversed(lifts):
        expanded = []
        for x in word:
            expanded.extend((a, b) if x == a else (-b, -a) if x == -a else (x,))
        word = tuple(expanded)
    return canonical(word)


def matchings(points):
    if not points:
        yield ()
        return
    a = points[0]
    for i in range(1, len(points)):
        for rest in matchings(points[1:i] + points[i + 1:]):
            yield ((a, points[i]),) + rest


def circular_word(edges, size):
    paired = {a: b for u, v in edges for a, b in ((u, v), (v, u))}
    anchor = min(map(abs, paired))
    word = [anchor]
    x = paired[-anchor]
    while x != anchor:
        word.append(x)
        x = paired[-x]
    return tuple(word) if len(word) == size else None


def ball(word, radius):
    original = adjacencies(word)
    seen = {word}
    yield word
    # Losing exactly one adjacency is impossible for a perfect matching.
    for count in range(2, min(len(word), radius) + 1):
        for removed in combinations(sorted(original), count):
            exposed = tuple(x for edge in removed for x in edge)
            kept = original.difference(removed)
            for replacement in matchings(exposed):
                candidate = circular_word((*kept, *replacement), len(word))
                if candidate is not None and candidate not in seen:
                    seen.add(candidate)
                    yield candidate


class Components:
    def __init__(self, vertices):
        self.root = {v: v for v in vertices}

    def find(self, v):
        while self.root[v] != v:
            self.root[v] = self.root[self.root[v]]
            v = self.root[v]
        return v

    def join(self, a, b):
        a, b = self.find(a), self.find(b)
        if a == b:
            return False
        self.root[a] = b
        return True


def mst(vertices, edges):
    comp = Components(vertices)
    result = []
    cost = 0
    for weight, a, b in sorted(edges):
        if comp.join(a, b):
            result.append((a, b))
            cost += weight
            if len(result) + 1 == len(vertices):
                break
    return cost, result


def subset_steiner(weights, required):
    """Use shortest-path relaxation on the dense contracted graph."""
    size = len(weights)
    all_vertices = range(size)
    terms = len(required)
    full = (1 << terms) - 1
    dp = [None] * (full + 1)
    trace = [None] * (full + 1)
    for mask in range(1, full + 1):
        parent = [None] * size
        if mask & (mask - 1) == 0:
            val = [float("inf")] * size
            val[required[mask.bit_length() - 1]] = 0
        else:
            val = [float("inf")] * size
            first = mask & -mask
            cut = (mask - 1) & mask
            while cut:
                if cut & first:
                    other = mask ^ cut
                    for v in all_vertices:
                        total = dp[cut][v] + dp[other][v]
                        if total < val[v]:
                            val[v] = total
                            parent[v] = ("split", cut)
                cut = (cut - 1) & mask
        pending = set(all_vertices)
        while pending:
            v = min(pending, key=val.__getitem__)
            pending.remove(v)
            for w in pending:
                better = val[v] + weights[v][w]
                if better < val[w]:
                    val[w] = better
                    parent[w] = ("edge", v)
        dp[mask], trace[mask] = val, parent
    root = required[0]
    todo = [(full, root)]
    visited = set()
    edges = set()
    while todo:
        mask, v = todo.pop()
        if (mask, v) in visited:
            continue
        visited.add((mask, v))
        step = trace[mask][v]
        if step is None:
            continue
        kind, u = step
        if kind == "split":
            todo.extend(((u, v), (mask ^ u, v)))
        else:
            edges.add(tuple(sorted((u, v))))
            todo.append((mask, u))
    return dp[full][root], edges


def exact_search(input_words):
    """Return (score, set of vertices, tree edges, excess, candidate count)."""
    reduced, lifts = condense(input_words)
    words = sorted(set(reduced))
    r = len(words)
    terminal = range(r)
    adjs = [adjacencies(w) for w in words]
    terminal_edges = [
        (len(adjs[a] - adjs[b]), a, b) for a, b in combinations(terminal, 2)
    ]
    upper, witness = mst(terminal, terminal_edges)
    gap = upper - 2 * (r - 1)
    forest = Components(terminal)
    fixed = []
    for weight, a, b in terminal_edges:
        if weight == 2 and forest.join(a, b):
            fixed.append((a, b))
    by_group = {}
    for v in terminal:
        by_group.setdefault(forest.find(v), []).append(v)
    groups = list(by_group.values())
    c = len(groups)

    def finish(score, edges):
        states = {v for e in edges for v in e} | set(terminal)
        expanded = {v: expand(words[v], lifts) for v in states}
        return (score, set(expanded.values()), [(expanded[a], expanded[b]) for a, b in edges],
                gap, len(words))

    if gap <= 2 or c <= 2:
        return finish(upper, witness)

    known = set(words)
    for word in words[:r]:
        for other in ball(word, (gap + 3) // 3):
            if other not in known:
                words.append(other)
                adjs.append(adjacencies(other))
                known.add(other)
    groups += [[v] for v in range(r, len(words))]
    size = len(groups)
    offset = 2 * (r - c)

    def between(a, b):
        return min((len(adjs[u] - adjs[v]), u, v) for u in groups[a] for v in groups[b])

    ordered = range(c)
    group_pairs = {
        (a, b): between(a, b) for a, b in combinations(ordered, 2)
    }
    one_extra = min((gap - 1) // 2, c - 2) <= 1
    if one_extra:
        best = upper
        for i in range(c, size):
            current = group_pairs | {(a, i): between(a, i) for a in ordered}
            weights = [(val[0], a, b) for (a, b), val in current.items()]
            result, tree = mst([*ordered, i], weights)
            if result + offset < best:
                best = result + offset
                witness = fixed + [current[a, b][1:] for a, b in tree]
        return finish(best, witness)

    pair = group_pairs | {
        (a, b): between(a, b) for b in range(c, size) for a in range(b)
    }
    weights = [[0] * size for _ in range(size)]
    for (a, b), (w, _, _) in pair.items():
        weights[a][b] = weights[b][a] = w
    best, edges = subset_steiner(weights, ordered)
    best += offset
    if best < upper:
        lifted = [pair[a, b][1:] for a, b in edges]
        best, witness = mst({x for edge in fixed + lifted for x in edge},
                            [(len(adjs[a] - adjs[b]), a, b) for a, b in fixed + lifted])
    return finish(min(best, upper), witness)
