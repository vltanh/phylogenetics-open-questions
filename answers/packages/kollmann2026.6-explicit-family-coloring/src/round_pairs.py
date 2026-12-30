"""Approximate mixed pair covers. SciPy proposes a solution, exact arithmetic checks the bound."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import ceil

from pairs import _align, _matching, _prepare


def _lp(tree, labels, split, required):
    """Nonnegative variables with an integer coefficient matrix."""
    equations, upper = [], []
    supply = ("budget",)
    for x in tree.labels:
        if x in required:
            upper.append(({("reserve", x): -1}, -1))
    totals = []
    for v, node in enumerate(tree.nodes):
        if not isinstance(node, tuple):
            totals.append({node: []})
            continue
        edges = split[v]
        loads = {**totals[node[0]], **totals[node[1]]}
        frees = {("free", v, x): 1 for x in labels[v]}
        frees[supply] = -1
        equations.append((frees, -len(edges)))
        for i, (x, y, _) in enumerate(edges):
            equations.append(({("loss", v, i, x): 1, ("loss", v, i, y): 1}, 1))
        for x in labels[v]:
            incident = [i for i, (a, b, _) in enumerate(edges) if x in (a, b)]
            charges = {("loss", v, i, x): -1 for i in incident if edges[i][2]}
            if charges:
                upper.append(({**charges, ("reserve", x): -1}, -len(charges)))
            free = ("free", v, x)
            space = {j: 1 for j in loads[x]}
            space[free], space[supply] = 1, -1
            upper.append((space, -len(incident)))
            loads[x] = [*loads[x], free, *(("loss", v, i, x) for i in incident)]
        totals.append(loads)
    for x, used in totals[-1].items():
        bound = {j: 1 for j in used}
        bound[("reserve", x)], bound[supply] = 1, -1
        upper.append((bound, 0))
    upper.append(({supply: -1}, -1))
    return supply, equations, upper


def _propose(supply, equations, upper, limit):
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix

    names = dict.fromkeys(name for row, _ in equations + upper for name in row)
    index = {x: i for i, x in enumerate(names)}
    cost = [int(x == supply) for x in index]

    def matrix(rows):
        if not rows:
            return None, None
        data, ii, jj = [], [], []
        for i, (terms, _) in enumerate(rows):
            for x, a in terms.items():
                data.append(a)
                ii.append(i)
                jj.append(index[x])
        return csr_matrix((data, (ii, jj)), shape=(len(rows), len(index))), [b for _, b in rows]

    result = linprog(cost, *matrix(upper), *matrix(equations), method="highs")
    if not result.success:
        raise ArithmeticError(result.message)
    # For the integer optimum every variable can be taken in [0, limit].
    # Penalize each dual violation by the largest possible contribution from that variable.
    residual = [-c for c in cost]
    lower = Fraction()
    for rows, dual, inequality in ((upper, result.ineqlin.marginals, True),
                                   (equations, result.eqlin.marginals, False)):
        for (row, b), value in zip(rows, dual, strict=True):
            w = Fraction(float(value))
            if inequality:
                w = min(w, 0)
            lower += b * w
            for x, a in row.items():
                residual[index[x]] += a * w
    lower -= limit * sum(max(0, value) for value in residual)
    return dict(zip(names, result.x, strict=True)), max(1, ceil(lower))


def _slots(tree, labels, split, required, p, budget):
    reserve = Counter({x: 1 for x in required})
    fixed = {}
    for v, edges in split.items():
        need = Counter()
        for i, (x, y, survive) in enumerate(edges):
            lost = x if p["loss", v, i, x] >= p["loss", v, i, y] else y
            fixed[v, i] = lost
            if survive:
                need[y if lost == x else x] += 1
        reserve |= need

    choices = {}
    stack = [(len(labels) - 1, reserve)]
    while stack:
        v, lower = stack.pop()
        node = tree.nodes[v]
        if not isinstance(node, tuple):
            continue
        edges = split[v]
        for i in range(len(edges)):
            x = fixed[v, i]
            choices[v, i] = [(x, r) for r in range(lower.get(x, 0), budget)]
        degree = Counter(x for a, b, _ in edges for x in (a, b))
        bound = {x: max(lower.get(x, 0), degree[x]) for x in labels[v]}
        for i in range(len(edges), budget):
            choices[v, i] = [(x, r) for x in labels[v] for r in range(bound[x], budget)]
        stack.extend((child, bound) for child in node)
    slots = _matching(choices)
    if slots is None:
        raise ArithmeticError("Numerical proposal has no eligible matching")
    return slots, reserve


def _restore(pool, forced):
    """Permute equal winners to send their marked rows to the specified positions."""
    grouped = defaultdict(list)
    for s, x, flag in pool:
        grouped[x, flag].append((s, x, flag))
    return [grouped[x, i in forced].pop() for i, (_, x, _) in enumerate(pool)]


def _construct(tree, labels, split, slots, reserve, k):
    pools = {}
    for v, node in enumerate(tree.nodes):
        if not isinstance(node, tuple):
            pools[v] = [((), node, i < reserve[node]) for i in range(k)]
            continue
        a, b = node
        edges = split[v]
        left, right = {}, {}
        for i, (x, y, _) in enumerate(edges):
            left[i], right[i] = x, y
        lost = [slots[v, i][0] for i in range(k)]
        for i in range(len(edges), k):
            (left if lost[i] in labels[a] else right)[i] = lost[i]
        lhs = _align(pools.pop(a), left)
        rhs = _align(pools.pop(b), right)
        winners = []
        possible = defaultdict(list)
        needed = defaultdict(set)
        for i, ((_, x, _), (_, y, _)) in enumerate(zip(lhs, rhs, strict=True)):
            assert lost[i] in (x, y)
            win = y if lost[i] == x else x
            winners.append(win)
            if i < len(edges) and edges[i][2]:
                needed[win].add(i)
            else:
                possible[win].append(i)
        protected = set()
        for x in labels[v]:
            spare = reserve[x] - len(needed[x])
            assert 0 <= spare <= len(possible[x])
            protected.update(needed[x], possible[x][:spare])
        lhs = _restore(lhs, {i for i in protected if winners[i] in labels[a]})
        rhs = _restore(rhs, {i for i in protected if winners[i] in labels[b]})
        pools[v] = [(lhs[i][0] + rhs[i][0] + ((lost[i], winners[i]),),
                     winners[i], i in protected) for i in range(k)]
    return tuple(dict.fromkeys(s for s, _, _ in pools[len(labels) - 1]))


def twice(tree, requests):
    """Return a lower bound and a cover of at most twice that size for nonempty requests.

    An empty list returns (0, ()). Inconclusive numerical proposals raise ArithmeticError.
    """
    requests = tuple(requests)
    labels, split, required, limit = _prepare(tree, requests, len(requests))
    if not requests:
        return 0, ()
    p, lower = _propose(*_lp(tree, labels, split, required), limit)
    slots, reserve = _slots(tree, labels, split, required, p, 2 * lower)
    rows = _construct(tree, labels, split, slots, reserve, 2 * lower)
    return lower, rows
