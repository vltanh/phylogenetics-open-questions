"""Rational checks of prefix truncation, terminal trees and oriented demands."""

from itertools import product


def truncate(p, denominator):
    """Numerators after doubling in state order and truncating to total one."""
    remaining = denominator
    q = []
    for v in p:
        taken = min(remaining, 2*v)
        q.append(taken)
        remaining -= taken
    assert remaining == 0
    return q


def variation(p, q):
    return sum(max(x-y, 0) for x, y in zip(p, q))


def tree(unary, parent):
    """The vertices are in topological order. Unary and message costs are integers."""
    dp = [list(row) for row in unary]
    answer = 0
    for v in reversed(range(len(parent))):
        u = parent[v]
        if u is None:
            answer += min(dp[v])
        else:
            cap = min(dp[v]) + 1
            for i, z in enumerate(dp[v]):
                dp[u][i] += min(z, cap)
    return answer


def integral(unary, parent, twigs, forced):
    """Exhaust states and retained attachments without simplifying terminal tables."""
    p = len(unary[0])
    optimum = float("inf")
    for x in product(range(p), repeat=len(unary)):
        cost = sum(z[s] for z, s in zip(unary, x))
        cost += sum(x[v] != x[u] for v, u in enumerate(parent) if u is not None)
        for i, (a, b, table) in enumerate(twigs):
            choices = (a, b) if forced is None else (forced[i],)
            cost += min(n + (x[w] != s) for s, n in enumerate(table) for w in choices)
        optimum = min(optimum, cost)
    return optimum


def experiment(unary, parent, twigs, probabilities, denominator):
    optimum = integral(unary, parent, twigs, None)
    base = sum(min(z) for _, _, z in twigs)
    cache = {}
    lower = float("inf")
    for p in product(probabilities, repeat=len(unary)):
        q = [truncate(z, denominator) for z in p]
        active = [list(row) for row in unary]
        choices = []
        mixed = 0
        for a, b, table in twigs:
            best = min(table)
            k = table.count(best)
            assert all(t == best for t in table[:k])
            masses = [sum(p[u][:k]) for u in (a, b)]
            chosen = a if masses[0] > masses[1] else b
            choices.append(chosen)
            fine = max(denominator - sum(masses), 0)
            assert sum(q[chosen][k:]) <= fine
            mixed += fine
            for s in range(k, len(table)):
                active[chosen][s] += 1

        def lp(mu, cost):
            avg = sum(x*y for v, row in enumerate(cost) for x, y in zip(mu[v], row))
            edge = sum(variation(mu[u], mu[v]) for v, u in enumerate(parent) if u is not None)
            return avg + edge

        relaxed = mixed + lp(p, unary)
        lower = min(lower, relaxed)
        upper = tree(active, parent)
        if tuple(choices) not in cache:
            cache[tuple(choices)] = integral(unary, parent, twigs, choices)
        assert upper + base == cache[tuple(choices)]
        assert upper * denominator <= lp(q, active) <= 2*relaxed
    assert lower <= (optimum - base) * denominator <= 2 * lower


def run():
    for count, denominator in [(3, 3), (4, 5)]:
        values = [w for w in product(range(denominator+1), repeat=count)
                  if sum(w) == denominator]
        for p, r in product(values, repeat=2):
            q = truncate(p, denominator)
            for k in range(count+1):
                assert sum(q[:k]) == min(denominator, 2*sum(p[:k]))
            assert variation(q, truncate(r, denominator)) <= 2*variation(p, r)
        if count == 3:
            experiment([(0, 2, 3), (1, 2, 0), (3, 0, 2)], [None, 0, 0],
                       [(0, 2, [1, 1, 2]), (1, 2, [2, 6, 4]), (0, 1, [0, 0, 0])],
                       values, denominator)
            experiment([(1, 1, 0)] * 3, [None, 0, 1],
                       [(i, (i+1) % 3, [0, 1, 1]) for i in range(3)], values, denominator)
    print("Terminal tables, prefix bounds, variation and oriented tree DP passed.")
