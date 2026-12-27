"""Minimum DLT cost and a witnessing scenario on a fixed, normalized host."""

from dataclasses import dataclass
from functools import cache
from itertools import count
from math import inf
from numbers import Rational


@dataclass(frozen=True)
class Hard:
    children: tuple


@dataclass(frozen=True)
class Leaf:
    position: int
    label: str


def splits(mask):
    """All unordered bipartitions of the set bits with the lowest bit on the left."""
    right = (mask - 1) & mask
    anchor = mask & -mask
    while right:
        if right & anchor == 0:
            yield mask ^ right, right
        right = (right - 1) & mask


def refinements(mask):
    """Rooted binary trees on marked child positions, with each topology emitted once."""
    if mask.bit_count() == 1:
        yield mask.bit_length() - 1
    else:
        for a, b in splits(mask):
            for left in refinements(a):
                for right in refinements(b):
                    yield left, right


def resolved_hosts(graph):
    nodes = [s for s, entry in graph.items() if not isinstance(entry, str)
             and entry[0] == "speciation" and len(entry) > 3]

    def extend(i, working):
        if i == len(nodes):
            yield working
            return
        root = nodes[i]
        children = graph[root][1:]
        for shape in refinements((1 << len(children)) - 1):
            new = dict(working)

            def install(v, node=None):
                if isinstance(v, int):
                    return children[v]
                if node is None:
                    node = object()
                new[node] = ("speciation", install(v[0]), install(v[1]))
                return node

            install(shape, root)
            yield from extend(i + 1, new)

    yield from extend(0, graph)


def postorder(host, root):
    done, stack, order = set(), set(), []

    def visit(s):
        if s in done:
            return
        if s in stack:
            raise ValueError("cyclic host")
        stack.add(s)
        entry = host[s]
        if not isinstance(entry, str):
            kind, *ports = entry
            if kind not in ("donor", "speciation", "hard") or len(ports) < 2:
                raise ValueError("invalid host branching")
            if kind == "donor" and len(ports) != 2:
                raise ValueError("a donor needs vertical and horizontal exits")
            for p in ports:
                visit(p)
        stack.remove(s)
        done.add(s)
        order.append(s)

    visit(root)
    if len(done) != len(host):
        raise ValueError("unreachable host vertex")
    return order


def assignment(rows):
    """Rectangular Hungarian search with forbidden entries and a dual check."""
    k, n = len(rows), len(rows[0])
    if k > n or any(min(line) == inf for line in rows):
        return inf, ()
    u = [0] + [min(line) for line in rows]
    v = [0] * (n+1)
    owner = [0] * (n+1)
    for i in range(1, k+1):
        owner[0] = i
        slack = [inf] * (n+1)
        prev = [0] * (n+1)
        seen, j = set(), 0
        while owner[j]:
            seen.add(j)
            r = owner[j]
            delta, target = inf, None
            for t in range(1, n+1):
                if t in seen:
                    continue
                w = rows[r-1][t-1]
                if w != inf:
                    gap = w - u[r] - v[t]
                    if gap < slack[t]:
                        slack[t], prev[t] = gap, j
                if slack[t] < delta:
                    delta, target = slack[t], t
            if target is None:
                return inf, ()
            for t in seen:
                u[owner[t]] += delta
                v[t] -= delta
            for t in range(1, n+1):
                if t not in seen and slack[t] != inf:
                    slack[t] -= delta
            j = target
        while j:
            owner[j] = owner[prev[j]]
            j = prev[j]
    plan = [None] * k
    for j in range(1, n+1):
        assert v[j] <= 0
        if owner[j]:
            plan[owner[j]-1] = j-1
        else:
            assert v[j] == 0
    assert all(u[i+1]+v[j+1] == rows[i][j] for i, j in enumerate(plan))
    assert all(u[i+1]+v[j+1] <= w for i, line in enumerate(rows) for j, w in enumerate(line))
    return sum(u[1:]) + sum(v[1:]), tuple(plan)


def minimum(rows, slope, intercept):
    """The first column selects an exact placement. Other columns denote exits."""
    k, d = len(rows), len(rows[0])-1

    @cache
    def cost(m):
        slots = [0] * k + [p for p in range(1, d+1) for _ in range(m)]
        val, plan = assignment([[line[t] for t in slots] for line in rows])
        if val == inf:
            return inf, ()
        return slope*m + intercept + val, tuple(slots[j] for j in plan)

    lo, hi = 0, k-1
    while lo < hi:
        m = (lo+hi)//2
        left = cost(m)[0]
        if left == inf or left > cost(m+1)[0]:
            lo = m+1
        else:
            hi = m
    return cost(lo)


def solve(gene, graph, root, costs=(1, 1, 1), *, loss_rule="2018"):
    """Return the optimum, the shared host and a nested placement, or (inf, None, None)."""
    dup, loss, transfer = costs
    if not all(isinstance(c, Rational) and c >= 0 for c in costs):
        raise ValueError("nonnegative rational costs required")
    if loss_rule not in ("2004", "2018"):
        raise ValueError("unknown donor loss rule")
    postorder(graph, root)
    answer = inf, None, None

    def fixed(host):
        order = postorder(host, root)
        positions = count()

        def join(children=(), occurrence=None):
            exact, below = {}, {}
            for s in order:
                entry = host[s]
                leaf = isinstance(entry, str)
                ports = () if leaf else entry[1:]
                donor = not leaf and entry[0] == "donor"
                d = len(ports)
                if occurrence is not None:
                    val, plan = (0, occurrence) if entry == occurrence.label else (inf, None)
                else:
                    lcost = loss if loss_rule == "2018" else 0
                    slope = dup + (lcost if donor else d*loss)
                    extra = [-lcost, transfer] if donor else [-loss]*d
                    choices, rows = [], []
                    for e, b in children:
                        targets = [e[s]] + [b[p] for p in ports]
                        choices.append(targets)
                        rows.append([val+t if val != inf else inf
                                     for (val, _), t in zip(targets, [dup]+extra)])
                    val, routes = minimum(rows, slope, -dup)
                    plan = tuple((p, line[p][1]) for p, line in zip(routes, choices))
                exact[s] = val, plan
                for i, p in enumerate(ports, 1):
                    toll = (0 if i == 1 else transfer+loss) if donor else (d-1)*loss
                    child, path = below[p]
                    if child != inf and child+toll < val:
                        val, plan = child+toll, ("pass", i, path)
                below[s] = val, plan
            return exact, below

        def table(g):
            if isinstance(g, str):
                return join(occurrence=Leaf(next(positions), g))
            hard = isinstance(g, Hard)
            parts = g.children if hard else g
            if len(parts) < 2:
                raise ValueError("a gene branching requires distinct child positions")
            tables = [table(p) for p in parts]
            if hard or len(parts) == 2:
                return join(tables)
            by_set = {1 << i: t for i, t in enumerate(tables)}
            full = (1 << len(parts)) - 1
            for mask in range(1, full+1):
                if mask in by_set:
                    continue
                trial = (join((by_set[a], by_set[b])) for a, b in splits(mask))
                best = next(trial)
                for other in trial:
                    for first, second in zip(best, other):
                        for s in order:
                            if second[s][0] < first[s][0]:
                                first[s] = second[s]
                by_set[mask] = best
            return by_set[full]

        exact, _ = table(gene)
        state = min(order, key=lambda s: exact[s][0])
        val, plan = exact[state]
        return val, host, (state, plan)

    for host in resolved_hosts(graph):
        candidate = fixed(host)
        if candidate[0] < answer[0]:
            answer = candidate
    return answer


def soft_score(gene, graph, root, costs=(1, 1, 1), *, loss_rule="2018"):
    """Optimum value with unmarked multifurcations interpreted as soft."""
    return solve(gene, graph, root, costs, loss_rule=loss_rule)[0]
