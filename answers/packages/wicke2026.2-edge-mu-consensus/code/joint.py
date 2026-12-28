"""Minimum edge-mu loss over rooted level-one networks with binary galls."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import count

from edge_mu import Graph, add


def subsets(mask):
    """Nonempty subsets of a bit mask, including itself."""
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask


def decode(plan):
    arcs, labels = [], {}
    identifiers = count()

    def build(node):
        root = next(identifiers)
        kind, *data = node
        if kind == "leaf":
            labels[root] = data[0]
        elif kind == "fork":
            for child in data[0]:
                arcs.append((root, build(child)))
        else:
            hybrid = next(identifiers)
            arcs.append((hybrid, build(data[0])))
            for arm in data[1:]:
                current = root
                for child in arm:
                    link = next(identifiers)
                    arcs.extend(((current, link), (link, build(child))))
                    current = link
                arcs.append((current, hybrid))
        return root

    root = build(plan)
    return Graph(root, tuple(arcs), labels)


def joint_median(profile, *, multifurcations=False):
    """Return a minimizing graph and exact loss for (Graph, rational weight) pairs.

    The root has no stem. Each gall has two arms, possibly one empty, and
    at least one ordinary exit. Only forks outside galls may be multifurcating.
    """
    total = baseline = Fraction(0)
    discount = defaultdict(Fraction)
    observed = set()
    alphabet = None
    for graph, weight in profile:
        weight = Fraction(weight)
        if alphabet is None:
            alphabet = graph.alphabet
        if graph.alphabet != alphabet or weight < 0:
            raise ValueError("Use a common leaf set and nonnegative weights.")
        total += weight
        for (tag, vector), m in graph.representation().items():
            observed.add(vector)
            baseline += weight * m
            discount[tag, vector] += 2 * weight * min(m, 2 if tag == "h" else 1)
    if not total:
        raise ValueError("The total weight must be positive.")

    def price(tag, v):
        return (2 if tag == "h" else 1) * total - discount.get((tag, v), 0)

    n = len(alphabet)
    zero = (0,) * n

    @cache
    def visible(mask):
        keep = set()
        if not mask:
            return keep
        for z in observed:
            if any(x == 0 and mask >> i & 1 for i, x in enumerate(z)):
                continue
            u = tuple(x if mask >> i & 1 else 0 for i, x in enumerate(z))
            while True:
                keep.add(u)
                if any(x % 2 for x in u):
                    break
                u = tuple(x // 2 for x in u)
        return keep

    def offer(table, mask, vector, cost, witness):
        key = vector if vector in visible(mask) else None
        if key not in table or cost < table[key][1]:
            table[key] = (vector, cost, witness)

    @cache
    def arm(h, mask):
        if not mask:
            return ((zero, Fraction(0), ()),)
        rows = {}
        for child in subsets(mask):
            for u, a, first in free(child):
                for v, b, tail in arm(h, mask ^ child):
                    s = add(u, v)
                    c = a + b + price("t", u) + price("t", add(h, s))
                    offer(rows, mask, s, c, (first,) + tail)
        return tuple(rows.values())

    @cache
    def forks(mask):
        rows = {}
        for child in subsets(mask):
            rest = mask ^ child
            if not rest:
                continue
            for u, a, first in free(child):
                start = a + price("t", u)
                if child < rest:
                    for v, b, last in free(rest):
                        offer(rows, mask, add(u, v), start + b + price("t", v),
                              ("fork", (first, last)))
                if multifurcations:
                    for v, b, (_, children) in forks(rest):
                        offer(rows, mask, add(u, v), start + b,
                              ("fork", (first,) + children))
        return tuple(rows.values())

    @cache
    def free(mask):
        if mask.bit_count() == 1:
            i = mask.bit_length() - 1
            u = tuple(int(j == i) for j in range(n))
            return ((u, Fraction(0), ("leaf", alphabet[i])),)
        rows = {}
        for row in forks(mask):
            offer(rows, mask, *row)
        for child in subsets(mask):
            rest = mask ^ child
            if not rest:
                continue
            for h, c, hybrid in free(child):
                base = c + price("t", h) + price("h", h)
                for left in subsets(rest):
                    right = rest ^ left
                    if left < right:
                        continue
                    for u, a, first in arm(h, left):
                        for v, b, last in arm(h, right):
                            offer(rows, mask, add(add(h, h), add(u, v)),
                                  base + a + b, ("gall", hybrid, first, last))
        return tuple(rows.values())

    def root_cost(row):
        return baseline + row[1] + price("r", row[0])

    best = min(free((1 << n) - 1), key=root_cost)
    for memo in (free, forks, arm, visible):
        memo.cache_clear()
    return decode(best[2]), root_cost(best)
