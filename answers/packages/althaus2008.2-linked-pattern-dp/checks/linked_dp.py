"""Exact linked parsimony over a single recombinant and distinct backbone edges."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache


def inputs(taxa, columns, alpha):
    columns = tuple(tuple(c) for c in columns)
    if (taxa < 4 or any(len(c) != taxa for c in columns) or
            not isinstance(alpha, (Fraction, int)) or alpha < 0):
        raise ValueError("Require a rectangular matrix, n >= 4 and a nonnegative Fraction or int")
    return columns, Fraction(alpha)


def pattern_runs(columns):
    """Canonical columns with positive run weights and the original site order."""
    patterns, weights, inverse = [], [], []
    for column in columns:
        labels = {}
        pattern = tuple(labels.setdefault(state, len(labels)) for state in column)
        if len(labels) <= 1:
            inverse.append(None)
            continue
        if patterns and patterns[-1] == pattern:
            weights[-1] += 1
        else:
            patterns.append(pattern)
            weights.append(1)
        inverse.append(len(patterns) - 1)
    return tuple(patterns), tuple(weights), tuple(inverse)


def splits(subset):
    """All unordered nontrivial bipartitions of a bit set."""
    first = subset & -subset
    rest = subset ^ first
    right = rest
    while right:
        yield subset ^ right, right
        right = (right - 1) & rest


def merge_tags(a, b):
    # () has no tags. A singleton tuple with value 2 denotes a legal pair.
    if not a or not b:
        t = a or b
        return (t[0], min(4, t[1] + 1)) if len(t) == 2 else t
    if len(a) == len(b) == 2 and a[0] != b[0] and a[1] + b[1] + 2 >= 4:
        return (2,)
    return None


def join(a, b, counts, blue):
    """Intersect or union Fitch masks, keeping one weighted baseline."""
    key = []
    inc = 0
    for u, v, w in zip(a, b, counts):
        if not blue:
            common = u & v
            key.append(common or (u | v))
            inc += w * (not common)
            continue
        a0, a1 = u[0] & v[0], u[1] & v[1]
        x = a0 or (u[0] | v[0])
        y = a1 or (u[1] | v[1])
        delta = u[2] + v[2] + (not a1) - (not a0)
        assert (delta == 0 or (delta == 1 and x & y == x)
                or (delta == -1 and x & y == y))
        inc += w * (not a0)
        key.append((x, y, delta))
    return tuple(key), inc


def subtree_tables(leaf_masks, counts, tagged=()):
    leaf_tag = {leaf: (k, 0) for k, leaf in enumerate(tagged)}

    @lru_cache(maxsize=None)
    def table(subset):
        if subset.bit_count() == 1:
            leaf = subset.bit_length() - 1
            return {(leaf_masks[leaf], leaf_tag.get(leaf, ())): (0, leaf)}
        result = {}
        for left, right in splits(subset):
            for (masks, tags), (cost, tree) in merge(left, right):
                old = result.get((masks, tags))
                if old is None or cost < old[0]:
                    result[masks, tags] = cost, tree
        return result

    def merge(left, right):
        for (a, ta), (ca, ua) in table(left).items():
            for (b, tb), (cb, ub) in table(right).items():
                tags = merge_tags(ta, tb)
                if tags is not None:
                    masks, inc = join(a, b, counts, bool(tagged))
                    yield (masks, tags), (ca + cb + inc, (ua, ub))

    return table, merge


def viterbi(pairs, order, alpha, traceback=False):
    """Integer-scaled Viterbi scan on ordered runs."""
    den, jump = alpha.denominator, alpha.numerator
    a = b = 0
    history = []
    for i, w in order:
        x, y = pairs[i]
        if traceback:
            history.append((int(a > b + jump), int(b < a + jump)))
        a, b = (min(a, b + jump) + den * w * x,
                min(b, a + jump) + den * w * y)
    if not traceback:
        return Fraction(min(a, b), den)
    k = int(b < a)
    result = []
    for row in reversed(history):
        result.append(k)
        k = row[k]
    return tuple(reversed(result))


def solve_uncompressed(taxa, columns, alpha):
    """Return (exact value, recombinant tree, tagged backbone, site history).

    Tips are zero-based. The tags have labels taxa and taxa+1. A pair of
    subtrees denotes their rooted binary join.
    """
    columns, alpha = inputs(taxa, columns, alpha)
    runs, weights, inverse = pattern_runs(columns)
    index = {}
    order = tuple((index.setdefault(p, len(index)), w) for p, w in zip(runs, weights))
    frequency = Counter()
    for i, w in order:
        frequency[i] += w
    counts = tuple(frequency[i] for i in range(len(index)))
    masks = tuple(tuple(1 << p[x] for p in index) for x in range(taxa))
    free = tuple((1 << (max(p) + 1)) - 1 for p in index)
    blue_tips = tuple(tuple((m, m, 0) for m in row) for row in masks)
    red_table, _ = subtree_tables(masks, counts)

    @lru_cache(maxsize=None)
    def history_cost(bits):
        return viterbi(bits, order, alpha)

    all_leaves = (1 << taxa) - 1
    tags = 3 << taxa
    best = None
    for red in range(1, all_leaves):
        blue = all_leaves ^ red
        if blue.bit_count() < 3:
            continue
        for (root, _), (base, red_tree) in red_table(red).items():
            tips = blue_tips + (
                tuple((m, u, 0) for u, m in zip(free, root)),
                tuple((u, m, 0) for u, m in zip(free, root)),
            )
            table, combine = subtree_tables(tips, counts, (taxa, taxa + 1))
            # The artificial root may sit on any edge off the path between tags.
            for left, right in splits(blue | tags):
                if left & tags and right & tags:
                    continue
                for (key, summary), (cost, tree) in combine(left, right):
                    assert summary == (2,)
                    # Normalize at the last join so both history charges are nonnegative.
                    bits = tuple((int(d < 0), int(d > 0)) for _, _, d in key)
                    shift = sum(w*x for w, (x, _) in zip(counts, bits))
                    score = base + cost - shift + history_cost(bits)
                    if best is None or score < best[0]:
                        best = score, red_tree, tree, bits
            table.cache_clear()
    value, u, b, bits = best
    schedule = viterbi(bits, order, alpha, traceback=True)
    k = schedule[0] if schedule else 0
    result = []
    for j in inverse:
        if j is not None:
            k = schedule[j]
        result.append(k)
    return value, u, b, tuple(result)


def representatives(taxa, columns):
    types = {}
    for x in range(taxa):
        row = tuple(col[x] for col in columns)
        types.setdefault(row, []).append(x)
    retained = [g[0] for g in types.values()]
    if len(retained) < 4:
        for g in types.values():
            retained.extend(g[1:1 + 4 - len(retained)])
            if len(retained) == 4:
                break
    kept = set(retained)
    extra = {g[0]: [x for x in g if x not in kept] for g in types.values()}
    return retained, extra


def solve(taxa, columns, alpha):
    """Preserve each distinct full row and retain at least four labels."""
    columns, alpha = inputs(taxa, columns, alpha)
    retained, extra = representatives(taxa, columns)
    core = tuple(tuple(col[i] for i in retained) for col in columns)
    value, red, blue, history = solve_uncompressed(len(retained), core, alpha)

    def expand(tree):
        if isinstance(tree, tuple):
            return tuple(map(expand, tree))
        if tree >= len(retained):
            return taxa + tree - len(retained)
        x = retained[tree]
        tips = [x, *extra.get(x, ())]
        while len(tips) > 1:
            pairs = zip(tips[::2], tips[1::2])
            tips = list(pairs) + (tips[-1:] if len(tips) % 2 else [])
        return tips[0]

    return value, expand(red), expand(blue), history
