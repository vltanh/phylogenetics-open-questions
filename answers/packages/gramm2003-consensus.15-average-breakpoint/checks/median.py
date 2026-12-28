"""Average-distance FPT solver for signed linear breakpoint medians."""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations


def edge(a, b):
    return (a, b) if a < b else (b, a)


def adjacencies(order):
    result = set()
    exit_port = 0
    for gene in order:
        entry = 2 * abs(gene) + int(gene < 0)
        result.add(edge(exit_port, entry))
        exit_port = entry ^ 1
    result.add(edge(exit_port, 1))
    return result


def read_order(matching, n):
    mate = {a: b for x, y in matching for a, b in ((x, y), (y, x))}
    if len(mate) != 2 * (n + 1):
        raise ValueError("incomplete extremity matching")
    order = []
    port = mate[0]
    while port != 1:
        if len(order) >= n:
            raise ValueError("disconnected tour")
        gene = port // 2
        order.append(-gene if port % 2 else gene)
        port = mate[port ^ 1]
    if len(order) != n:
        raise ValueError("tour omits a component")
    return tuple(order)


@dataclass(frozen=True)
class Option:
    entry: int
    exit: int
    cut: tuple | None


def blocks(n, fixed, heavy):
    """Paths have two orientations; proper cycles can open at a heavy edge."""
    graph = [[v ^ 1] for v in range(2 * (n + 1))]
    for a, b in fixed:
        graph[a].append(b)
        graph[b].append(a)
    groups = []
    seen = set()
    for start in range(len(graph)):
        if start in seen:
            continue
        todo = [start]
        seen.add(start)
        vertices = []
        while todo:
            a = todo.pop()
            vertices.append(a)
            for b in graph[a]:
                if b not in seen:
                    seen.add(b)
                    todo.append(b)
        ends = [a for a in vertices if len(graph[a]) == 1]
        if ends:
            a, b = ends
            groups.append([Option(a, b, None), Option(b, a, None)])
        elif len(vertices) == len(graph):
            return None  # All fixed edges already form a whole tour.
        else:
            options = []
            for a in vertices:
                b = graph[a][1]
                if edge(a, b) in heavy:
                    options.append(Option(a, b, edge(a, b)))
            groups.append(options)
    return groups


def complete(groups, fixed, weight):
    """Choose a cyclic ordering and one oriented opening per block."""
    p = len(groups)
    fixed_score = sum(weight[e] for e in fixed)
    best = None
    for first in groups[0]:
        # Each layer holds (selected mask, exit port) -> best additional score.
        table = {(1, first.exit): -weight[first.cut]}
        parents = {}
        for _ in range(1, p):
            nxt = {}
            for (mask, last), value in table.items():
                for j in range(1, p):
                    if mask & (1 << j):
                        continue
                    for opt in groups[j]:
                        key = (mask | (1 << j), opt.exit)
                        link = edge(last, opt.entry)
                        score = value + weight[link] - weight[opt.cut]
                        if key not in nxt or score > nxt[key]:
                            nxt[key] = score
                            parents[key] = ((mask, last), opt.cut, link)
            table = nxt
        for key, value in table.items():
            link = edge(key[1], first.entry)
            total = fixed_score + value + weight[link]
            if best is None or best[0] < total:
                matching = set(fixed)
                if first.cut is not None:
                    matching.remove(first.cut)
                matching.add(link)
                back = key
                while back in parents:
                    back, cut, added = parents[back]
                    if cut is not None:
                        matching.remove(cut)
                    matching.add(added)
                best = (total, matching)
    return best


def solve(profile, budget):
    """Return (minimum total distance, signed witness) if within budget."""
    if not profile or budget < 0:
        raise ValueError("need a nonempty profile and a nonnegative budget")
    n = len(profile[0])
    labels = set(range(1, n + 1))
    weight = Counter()
    for order in profile:
        if len(order) != n or {abs(g) for g in order} != labels:
            raise ValueError("input must comprise signed permutations on the same genes")
        weight.update(adjacencies(order))
    if not n:
        return (0, ())
    k = len(profile)
    budget = min(budget, k * (n + 1))
    r = (budget + k - 1) // k
    medium = [e for e, w in weight.items() if k < 2 * w and 6 * w <= 5 * k]
    heavy = {e for e, w in weight.items() if 6 * w > 5 * k}
    if len(medium) > 8 * r:
        return None
    best = None
    for size in range(len(medium) + 1):
        for selected in combinations(medium, size):
            fixed = heavy.union(selected)
            groups = blocks(n, fixed, heavy)
            if groups is None:
                candidate = (sum(weight[e] for e in fixed), fixed)
            elif len(groups) > 2 * r or any(not options for options in groups):
                continue
            else:
                candidate = complete(groups, fixed, weight)
            if candidate is not None and (best is None or best[0] < candidate[0]):
                best = candidate
    if best is None:
        return None
    distance = k * (n + 1) - best[0]
    if distance > budget:
        return None
    return distance, read_order(best[1], n)
