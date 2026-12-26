"""Sparse quartet queries for oriented split systems on range(n) with anchor 0."""
from functools import cache
from itertools import combinations


def stream(n, candidates, ask):
    """ask(q) returns a partition as a frozenset of frozensets. Require exact feasibility."""
    splits = list(candidates)
    m = len(splits)
    if n < 4 or m < n-3 or len(set(splits)) != m:
        raise ValueError("Expected a set of candidate splits and at least four taxa")
    by_size = [[] for _ in range(n)]
    matrix = []
    for i, side in enumerate(splits):
        if not 2 <= len(side) <= n-2 or not all(0 < x < n for x in side):
            raise ValueError("Invalid split")
        row = bytearray(n)
        for x in side:
            row[x] = 1
        by_size[len(side)].append(i)
        matrix.append(row)
    splits.append(frozenset(range(n)))
    stacks = [[m] for _ in range(n)]
    live = [True]*(m+1)
    probes = []

    def top(x):
        while not live[stacks[x][-1]]:
            stacks[x].pop()
        return stacks[x][-1]

    for bucket in reversed(by_size):
        for i in bucket:
            side = splits[i]
            while live[i]:
                x = min(side)
                j = top(x)
                y = next((t for t in range(1, n) if matrix[i][t] and top(t) != j), None)
                if y is None:
                    for t in side:
                        stacks[t].append(i)
                    break
                if len(splits[j]) > len(splits[top(y)]):
                    x, y, j = y, x, top(y)
                z = next(t for t in splits[j] if not matrix[i][t])
                q = frozenset((0, x, y, z))
                if len(probes) >= m-(n-3):
                    raise ValueError("Exact budget exhausted")
                u = ask(q)
                probes.append((q, u))
                live[i] = frozenset((x, y)) in u
                live[j] = frozenset((x, z)) in u
                if live[i] and live[j]:
                    raise ValueError("Invalid resolution")
    tree = frozenset(splits[i] for i in range(m) if live[i])
    if len(tree) != n-3:
        raise ValueError("No complete tree survives")
    return tree, probes


def enumerate_trees(n, allowed):
    """Branch on a conflict. Every feasible tree lacks at least one endpoint."""
    found = set()

    def visit(pool):
        if len(pool) < n-3:
            return
        for a, b in combinations(pool, 2):
            if a & b and a - b and b - a:
                if len(pool) > n-3:
                    visit(pool - {a})
                    visit(pool - {b})
                return
        if len(pool) == n-3:
            found.add(pool)

    visit(frozenset(allowed))
    return frozenset(found)


def representatives(n, fixed):
    """One representative from each branch around an unresolved scaffold vertex."""
    ingroup = frozenset(range(1, n))
    clusters = fixed | {ingroup} | {frozenset((x,)) for x in ingroup}
    children = {a: [] for a in clusters}
    for a in clusters - {ingroup}:
        parent = min((b for b in clusters if a < b), key=len)
        children[parent].append(min(a))
    return {frozenset(q) for leaves in children.values()
            for q in combinations([0, *leaves], 4)}


def policy(family, supports, display):
    """Return minimax depth, chosen probes and all reachable nonempty states."""
    if not family:
        raise ValueError("Infeasible guide set")
    labels = {(t, q): display(t, q) for q in supports for t in family}
    moves = {}
    states = set()

    @cache
    def solve(state):
        states.add(state)
        if len(state) == 1:
            return 0
        best = len(state)
        for q in supports:
            parts = {}
            for tree in state:
                parts.setdefault(labels[tree, q], set()).add(tree)
            if len(parts) > 1:
                depth = 1 + max(solve(frozenset(part)) for part in parts.values())
                if depth < best:
                    best = depth
                    moves[state] = q
        if state not in moves:
            raise ValueError("Supports fail to separate the feasible trees")
        return best

    return solve(frozenset(family)), moves, states


def substitutes(n, a, b):
    """Supply n-3 witnesses from single substitutions in the conflict regions."""
    regions = (a-b, b-a, a & b, frozenset(range(n))-a-b)
    base = frozenset(min(region) for region in regions)
    yield base
    for region in regions:
        fixed = base - region
        for x in region-base:
            yield fixed | {x}


def first_conflict(n, ordered):
    """Find a crossing pair in a decreasing-size scan, or certify compatibility."""
    top = [frozenset(range(n))]*n
    for side in ordered:
        x = min(side)
        for y in side:
            if top[x] is not top[y]:
                return side, min((top[x], top[y]), key=len)
        for y in side:
            top[y] = side
    return None


def resilient(n, candidates, ask, errors, erasures):
    """Recover from bounded adversarial faults. The callback returns None for an erasure."""
    if errors < 0 or erasures < 0 or n < 4 or 2*errors+erasures+1 > n-3:
        raise ValueError("Expected 2*errors + erasures + 1 <= n-3 and nonnegative budgets")
    splits = list(candidates)
    if len(splits) < n-3 or len(set(splits)) != len(splits):
        raise ValueError("The split pool must be a set of size at least n-3")
    by_size = [[] for _ in range(n)]
    for side in splits:
        if not 2 <= len(side) <= n-2 or not all(0 < x < n for x in side):
            raise ValueError("Invalid split")
        by_size[len(side)].append(side)
    live = [s for bucket in reversed(by_size) for s in bucket]
    strikes = dict.fromkeys(live, 0)
    budget = (len(splits)-(n-3))*(errors+1)+errors+erasures
    replies = {}
    missing = 0
    while pair := first_conflict(n, live):
        if len(replies) >= budget:
            raise ValueError("Budget exhausted before compatibility")
        q = next((q for q in substitutes(n, *pair) if q not in replies), None)
        if q is None:
            raise ValueError("No unused witness for a surviving conflict")
        reply = ask(q)
        replies[q] = reply
        if reply is None:
            missing += 1
            if missing > erasures:
                raise ValueError("Erasure budget exceeded")
            continue
        if len(reply) != 2 or any(len(s) != 2 for s in reply) or frozenset.union(*reply) != q:
            raise ValueError("Invalid resolution")
        for side in live:
            if len(q & side) == 2 and q & side not in reply:
                strikes[side] += 1
        live = [s for s in live if strikes[s] <= errors]
    if len(live) != n-3:
        raise ValueError("No complete tree survives")
    return frozenset(live), replies
