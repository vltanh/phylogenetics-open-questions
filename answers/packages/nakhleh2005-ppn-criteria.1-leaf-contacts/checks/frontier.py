"""Enumerate the Pareto frontier on a menu of dated genetic trees."""

from itertools import combinations, product
import json
from pathlib import Path
import sys


def check_tree(t, n):
    parent, date, leaves = t["parent"], t["date"], t["samples"]
    size = len(parent)
    if size == 0 or len(date) != size:
        raise ValueError("An entry needs a date and parent at each vertex")
    if any(type(x) is not int or not 0 <= x < size for x in parent):
        raise ValueError("Parent indices must be in the vertex range")
    if any(type(d) is not int or d < 0 for d in date):
        raise ValueError("Use nonnegative integer dates")
    if sum(x == p for x, p in enumerate(parent)) != 1 or any(
            date[p] >= date[x] for x, p in enumerate(parent) if x != p):
        raise ValueError("Use a single self-parent root and earlier genetic parents")
    if len(set(leaves)) != n or set(leaves) != set(range(size)) - {
            p for i, p in enumerate(parent) if i != p} or len(leaves) != n:
        raise ValueError("List each genetic leaf in character order")
    pairs = {(u, v) for u, v in combinations(range(size), 2) if date[u] == date[v]}
    if "allow" in t:
        allow = {tuple(sorted(e)) for e in t["allow"]}
        if not allow <= pairs:
            raise ValueError("Allowed contacts must join distinct contemporaries")
        pairs = allow
    return sorted(pairs)


def displayed(t, pairs):
    """Emit resolutions with offspring lists, skipping directed cycles."""
    parent = t["parent"]
    root = next(i for i, p in enumerate(parent) if i == p)
    options = [[p] for p in parent]
    for x, y in pairs:
        options[x].append(y)
        options[y].append(x)
    for q in product(*options):
        children = [[] for _ in q]
        support = set()
        for x, y in enumerate(q):
            if x != root:
                children[y].append(x)
            if y != parent[x]:
                support.add(tuple(sorted((x, y))))
        order = [root]
        for x in order:
            order.extend(children[x])
        if len(order) == len(q):
            assert len(support) == sum(u != v for u, v in zip(q, parent))
            yield frozenset(support), q, children, order


def convex(t, row, q, children, order):
    """Minimize genetic changes with equality forced on contact arcs."""
    states = sorted(set(row))
    fixed = dict(zip(t["samples"], row))
    bad = len(q) + 1
    costs = [{} for _ in q]
    for x in reversed(order):
        for state in states:
            if fixed.get(x, state) != state:
                costs[x][state] = bad
                continue
            value = 0
            for y in children[x]:
                child = costs[y]
                if q[y] != t["parent"][y]:
                    value += child[state]
                else:
                    value += min(child[state], 1 + min(child.values()))
            costs[x][state] = value
    return min(costs[order[0]].values()) == len(states) - 1


def minimal(pool):
    """Keep a witness for each undominated pair of edge set and loan count."""
    out = {}
    for edges in sorted(pool, key=lambda x: (len(x), sorted(x))):
        value = pool[edges]
        if not any(k <= edges and v[0] <= value[0] for k, v in out.items()):
            out[edges] = value
    return out


def table(t, patterns, pairs):
    answer = [{} for _ in patterns]
    for edges, q, children, order in displayed(t, pairs):
        for row, pool in zip(patterns, answer):
            if edges in pool or any(k < edges for k in pool):
                continue
            if convex(t, row, q, children, order):
                pool[edges] = len(edges), q
    return [minimal(pool) for pool in answer]


def combine(rows, weights):
    if len(rows) != len(weights):
        raise ValueError("One multiplicity per row is required")
    partial = {frozenset(): (0, ())}
    for options, weight in zip(rows, weights):
        pool = {}
        for left, (base, trace) in partial.items():
            for right, (extra, q) in options.items():
                contacts = left | right
                cost = base + weight * extra
                if contacts not in pool or cost < pool[contacts][0]:
                    pool[contacts] = cost, trace + (q,)
        partial = minimal(pool)
    return partial


def solve(data):
    patterns = data["patterns"]
    weights = data.get("weights", [1] * len(patterns))
    if not patterns or not patterns[0] or len(set(map(len, patterns))) != 1:
        raise ValueError("Use nonempty, fully observed characters of equal length")
    if not all(type(s) is int for row in patterns for s in row):
        raise ValueError("Use integer state labels")
    if len(weights) != len(patterns) or not all(type(w) is int and w > 0 for w in weights):
        raise ValueError("Provide a positive integer weight for each character")
    possibilities = {}
    for index, t in enumerate(data["trees"]):
        pairs = check_tree(t, len(patterns[0]))
        rows = table(t, patterns, pairs)
        bad = sum(w for a, w in zip(rows, weights) if frozenset() not in a)
        for contacts, (cost, trace) in combine(rows, weights).items():
            score = bad, len(contacts), cost
            possibilities.setdefault(score, dict(score=score, tree=index,
                                                 contacts=sorted(contacts), histories=trace))
    return [possibilities[s] for s in sorted(possibilities)
            if not any(v != s and all(x <= y for x, y in zip(v, s))
                       for v in possibilities)]


if __name__ == "__main__":
    data = json.loads(Path(sys.argv[1]).read_text())
    print(json.dumps(solve(data), indent=2))
