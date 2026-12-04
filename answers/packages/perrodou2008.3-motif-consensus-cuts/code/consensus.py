"""Exact motif placement and graph-cut certificates on supplied evidence."""
from collections import deque
from fractions import Fraction as F
from itertools import combinations, product


def ensemble_tables(candidates, width, alignments, pair_penalty=F(0)):
    """Starts or None in each row; alignment maps residues to display columns."""
    evidence = {}
    for i, j in combinations(range(len(candidates)), 2):
        rows = []
        for a in candidates[i]:
            row = []
            for b in candidates[j]:
                if a is None or b is None:
                    row.append(F(0))
                else:
                    matches = sum(weight * sum(columns[i][a+t] == columns[j][b+t]
                                               for t in range(width))
                                  for weight, columns in alignments)
                    row.append((1 + pair_penalty) * matches - pair_penalty * width)
            rows.append(tuple(row))
        evidence[i, j] = tuple(rows)
    return evidence


def screen_labels(likelihood_ratios, prior_weights, alpha):
    """Return labels passing a finite background union bound."""
    terms = zip(likelihood_ratios, prior_weights, strict=True)
    return tuple(i for i, (ratio, weight) in enumerate(terms) if alpha * weight * ratio >= 1)


def objective(unary, evidence, labels):
    return (sum(row[a] for row, a in zip(unary, labels, strict=True))
            + sum(table[labels[i]][labels[j]] for (i, j), table in evidence.items()))


def minors(table):
    return tuple(tuple(table[a][b] + table[a+1][b+1] - table[a+1][b] - table[a][b+1]
                       for b in range(len(table[0])-1)) for a in range(len(table)-1))


def orient(unary, evidence):
    """Choose signs by a spanning forest of sign-uniform nonzero tables."""
    adj = [[] for _ in unary]
    classified = {}
    for (i, j), table in evidence.items():
        signs = {1 if x > 0 else -1 for row in minors(table) for x in row if x}
        classified[i, j] = signs
        if len(signs) == 1:
            reverse = -1 in signs
            adj[i].append((j, reverse))
            adj[j].append((i, reverse))
    flags = [None] * len(unary)
    for start in range(len(unary)):
        if flags[start] is not None:
            continue
        flags[start] = False
        queue = [start]
        for i in queue:
            for j, reverse in adj[i]:
                if flags[j] is None:
                    flags[j] = flags[i] ^ reverse
                    queue.append(j)
    bad = {(i, j) for (i, j), signs in classified.items()
           if len(signs) > 1 or (len(signs) == 1 and ((-1 in signs) != (flags[i] ^ flags[j])))}
    return tuple(flags), bad


def reorder(unary, evidence, flags):
    permutation = tuple(tuple(reversed(range(len(row)))) if flag else tuple(range(len(row)))
                        for row, flag in zip(unary, flags, strict=True))
    return (
        tuple(tuple(row[a] for a in order) for row, order in zip(unary, permutation, strict=True)),
        {(i, j): tuple(tuple(table[a][b] for b in permutation[j]) for a in permutation[i])
         for (i, j), table in evidence.items()},
        permutation
    )


def cut_side(n, arcs, source, sink):
    """An exact rational source side via residual augmenting paths."""
    residual = [{} for _ in range(n)]
    for a, b, w in arcs:
        residual[a][b] = residual[a].get(b, F(0)) + w
        residual[b].setdefault(a, F(0))
    while True:
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            a = queue.popleft()
            for b, w in residual[a].items():
                if w > 0 and b not in parent:
                    parent[b] = a
                    queue.append(b)
        if sink not in parent:
            return frozenset(parent)
        path = []
        at = sink
        while at != source:
            prev = parent[at]
            path.append((prev, at))
            at = prev
        flow = min(residual[a][b] for a, b in path)
        for a, b in path:
            residual[a][b] -= flow
            residual[b][a] += flow


def relaxed_cut(unary, evidence, fixed=None):
    """Solve the positive-minor relaxation; give lower and upper objectives."""
    fixed = {} if fixed is None else fixed
    sized = [len(row)-1 for row in unary]
    indices = {}
    count = 0
    linear = []
    arcs = []
    for i, row in enumerate(unary):
        for a in range(sized[i]):
            indices[i, a] = count
            linear.append(row[a+1] - row[a])
            count += 1

    rejected = []
    for (i, j), table in evidence.items():
        for a in range(sized[i]):
            linear[indices[i, a]] += table[a+1][0] - table[a][0]
        for b in range(sized[j]):
            linear[indices[j, b]] += table[0][b+1] - table[0][b]
        for a, row in enumerate(minors(table)):
            for b, change in enumerate(row):
                if i in fixed or j in fixed:
                    if i in fixed and j in fixed:
                        continue
                    if i in fixed and fixed[i] > a:
                        linear[indices[j, b]] += change
                    if j in fixed and fixed[j] > b:
                        linear[indices[i, a]] += change
                elif change > 0:
                    x, y = indices[i, a], indices[j, b]
                    arcs.append((x, y, change))
                    linear[x] += change
                elif change < 0:
                    rejected.append((i, j, a, b, -change))

    source, sink = count, count + 1
    for x, c in enumerate(linear):
        if c > 0:
            arcs.append((source, x, c))
        elif c < 0:
            arcs.append((x, sink, -c))
    hard = 1 + sum(w for _, _, w in arcs)
    for i in range(len(unary)):
        for a in range(1, sized[i]):
            arcs.append((indices[i, a], indices[i, a-1], hard))
    for i, a in fixed.items():
        for b in range(sized[i]):
            v = indices[i, b]
            arcs.append((source, v, hard) if a > b else (v, sink, hard))

    side = cut_side(count+2, arcs, source, sink)
    labels = tuple(sum(indices[i, a] in side for a in range(sized[i])) for i in range(len(unary)))
    lower = objective(unary, evidence, labels)
    upper = lower + sum(c for i, j, a, b, c in rejected if labels[i] > a and labels[j] > b)
    return labels, lower, upper


def consensus(unary, evidence, max_fixed=None):
    """Try exact row-cover conditioning, or return a certified relaxation."""
    flags, bad = orient(unary, evidence)
    us, es, orders = reorder(unary, evidence, flags)
    # Take one endpoint per remaining bad edge. This valid cover can be
    # supplied or improved by the caller before enumerating choices.
    remaining = set(bad)
    cover = []
    while remaining:
        i, _ = min(remaining)
        cover.append(i)
        remaining = {edge for edge in remaining if i not in edge}
    if max_fixed is not None and len(cover) > max_fixed:
        labels, lo, hi = relaxed_cut(us, es)
    else:
        options = (range(len(us[i])) for i in cover)
        labels, lo, hi = max((relaxed_cut(us, es, dict(zip(cover, a, strict=True)))
                              for a in product(*options)), key=lambda item: item[1])
        assert lo == hi
    return tuple(orders[i][a] for i, a in enumerate(labels)), lo, hi, len(cover)
