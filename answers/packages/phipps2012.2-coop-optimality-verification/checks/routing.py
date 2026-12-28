"""Dual cut tests and exact route selection using bounded integer prices."""

from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations, product
from math import prod

from maps import adjacency


def cut_tests(f, support, bases):
    """Complements give the same extension problem. Pin the exceptional gaps."""
    tests = set()
    for l, r in combinations(range(len(bases)), 2):
        fixed = sum(1 << base for i, base in enumerate(bases)
                    if l <= i < r and base >= f)
        constraints = set()
        for i, j in support:
            u, v, a, b = bases[i], bases[j], int(l <= i < r), int(l <= j < r)
            if u > v:
                u, v, a, b = v, u, b, a
            constraints.add((u, v, a, b))
        tests.add((fixed, tuple(sorted(constraints))))
    return tuple(sorted(tests))


def simple_paths(graph, a, b):
    def visit(path):
        if path[-1] == b:
            yield path
            return
        for z, _ in graph[path[-1]]:
            if z not in path:
                yield from visit(path + (z,))
    yield from visit((a,))


def shortest(graph, prices, a, b):
    todo = [(0, a, (a,))]
    done = set()
    while todo:
        cost, v, path = heappop(todo)
        if v in done:
            continue
        if v == b:
            return path
        done.add(v)
        for y, e in graph[v]:
            if y not in done:
                heappush(todo, (cost + prices[e], y, path + (y,)))
    raise ValueError("Unreachable core endpoints")


def tight(path, colors, a, b):
    changes, state = 0, a
    for vertex in path:
        nxt = colors >> vertex & 1
        changes += state != nxt
        state = nxt
    return changes + (state != b) == (a != b)


def valid_at_prices(f, graph, demands, tests, prices):
    paths = {(u, v): shortest(graph, prices, u, v) for u, v in demands}
    for fixed, requirements in tests:
        if not any(all(tight(paths[u, v], fixed | state, a, b)
                       for u, v, a, b in requirements) for state in range(1 << f)):
            return False
    return True


def price_search(f, edges, tests):
    demands = sorted({(u, v) for u, v, _, _ in tests[0][1]})
    size = 1 + max([f - 1] + [v for _, v in edges] + [v for _, v in demands])
    graph = adjacency(edges, size)
    if any(next(simple_paths(graph, u, v), None) is None for u, v in demands):
        return False
    return any(valid_at_prices(f, graph, demands, tests, p)
               for p in product(range(len(tests) + 1), repeat=len(edges)))


def mask_table(f, path, tests):
    """An entry is a bitset of face colorings satisfying one cut for this path."""
    u, v = path[0], path[-1]
    result = []
    for fixed, demands in tests:
        comparisons = [(a, b) for x, y, a, b in demands if (x, y) == (u, v)]
        mask = 0
        for state in range(1 << f):
            if all(tight(path, fixed | state, a, b) for a, b in comparisons):
                mask |= 1 << state
        if not mask:
            return None
        result.append(mask)
    return tuple(result)


def intersect(search, masks):
    if not search:
        return True
    for option in search[0]:
        joint = tuple(a & b for a, b in zip(masks, option))
        if all(joint) and intersect(search[1:], joint):
            return True
    return False


@lru_cache(maxsize=2048)
def feasible(f, edges, tests):
    """Choose paths directly if the product of options fits the price budget."""
    demands = sorted({(u, v) for u, v, _, _ in tests[0][1]})
    size = 1 + max([f - 1] + [v for _, v in edges] + [v for _, v in demands])
    graph = adjacency(edges, size)
    allowed = ((1 << (1 << f)) - 1,) * len(tests)
    choices = []
    for u, v in demands:
        options = {mask_table(f, path, tests) for path in simple_paths(graph, u, v)}
        options.discard(None)
        choices_here = [p for p in options if not any(
            p != q and all(a | b == b for a, b in zip(p, q)) for q in options)]
        if not choices_here:
            return False
        if len(choices_here) == 1:
            allowed = tuple(a & b for a, b in zip(allowed, choices_here[0]))
            if not all(allowed):
                return False
        else:
            choices.append(choices_here)
    if prod(map(len, choices)) > (len(tests) + 1) ** len(edges):
        return price_search(f, edges, tests)
    return intersect(sorted(choices, key=len), allowed)
