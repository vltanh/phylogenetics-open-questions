"""Exact worst-case minimum support of one Fitch root state on binary trees.

Zero denotes an unreachable canonical size in a profile. A leaf is integer
state 0,...,r-1; a fork is a pair or a JSON two-item list. State zero is
the target. Run "python profiles.py n r" to obtain both a worst-case shape
and an optimal coloring on it; the printed colored tree supplies both.
"""
from __future__ import annotations

import argparse
import json


def transitions(left, right):
    """Yield output size, support cost, and child-message instructions."""
    r = len(left)
    for u, cost in enumerate(left, 1):
        if cost and u < r:
            yield u+1, cost, (u, 0)
    for v, cost in enumerate(right, 1):
        if cost and v < r:
            yield v+1, cost, (0, v)
    for u, first in enumerate(left, 1):
        if first:
            for v, second in enumerate(right, 1):
                if second:
                    yield max(1, u+v-r), first+second, (u, v)


def combine(left, right):
    costs = [0] * len(left)
    for size, cost, _ in transitions(left, right):
        if not costs[size-1] or cost < costs[size-1]:
            costs[size-1] = cost
    return tuple(costs)


def easier(left, right):
    """Every positive right entry admits a no-costlier left entry at this or a smaller size."""
    least = None
    for a, b in zip(left, right):
        if a:
            least = a if least is None else min(least, a)
        if b and (least is None or least > b):
            return False
    return True


def frontier(level):
    return {p: split for p, split in level.items()
            if all(not easier(p, q) or easier(q, p) for q in level)}


def build_levels(n, r, leaf, merge, prune):
    if type(n) is not int or type(r) is not int or n < 1 or r < 1:
        raise ValueError("n and r must be positive integers")
    levels = [{}, {leaf: None}]
    for total in range(2, n+1):
        level = {}
        for a in range(1, total//2+1):
            b = total-a
            for p in levels[a]:
                for q in levels[b]:
                    if a == b and p > q:
                        continue
                    v = merge(p, q)
                    if v not in level:
                        level[v] = (a, p, b, q)
        levels.append(frontier(level) if prune else level)
    return levels



def tables(n, r, prune=False):
    return build_levels(n, r, (1,) + (0,)*(r-1), combine, prune)


def cap_options(left, right, budget):
    """Every binary option can saturate its right budget because costs decrease."""
    r = len(left)
    if budget > 1:
        yield left[budget-2], (budget-1, 0)
        yield right[budget-2], (0, budget-1)
    for u in range(1, r+1):
        v = min(r, r+budget-u)
        yield left[u-1] + right[v-1], (u, v)


def cap_combine(left, right):
    return tuple(min(cost for cost, _ in cap_options(left, right, i))
                 for i in range(1, len(left)+1))


def cap_tables(n, r, prune=False):
    return build_levels(n, r, (1,)*r, cap_combine, prune)


def flat(levels, size, p, state):
    split = levels[size][p]
    if split is None:
        return state
    a, left, b, right = split
    return flat(levels, a, left, state), flat(levels, b, right, state)


def capped_coloring(levels, n, profile, budget=1):
    """Choose optimal child budgets, then realize their actual message sizes."""
    r = len(profile)
    if not 1 <= budget <= r:
        raise ValueError("the cap must lie between one and the alphabet size")
    universe = set(range(r))

    # First recover the actual tree and the minimum realized message sizes.
    # A zero child budget designates a constant-colored subtree.
    nodes = [(n, profile, budget)]
    children = []
    width = []
    for size, p, cap in nodes:
        split = levels[size][p]
        if split is None:
            children.append(None)
            width.append(int(cap > 0))
            continue
        a, left, b, right = split
        u, v = (next(instruction for cost, instruction in cap_options(left, right, cap)
                     if cost == p[cap-1]) if cap else (0, 0))
        children.append((len(nodes), len(nodes)+1))
        nodes.extend(((a, left, u), (b, right, v)))
        width.append(0)
    for idx in reversed(range(len(nodes))):
        if children[idx] is not None:
            left, right = children[idx]
            x, y = width[left], width[right]
            if x and y:
                width[idx] = max(1, x+y-r)
            elif x or y:
                width[idx] = max(x, y)+1

    # Assign concrete alphabets top-down. The two child messages either
    # intersect in exactly the requested set, or adjoin one fresh state.
    wanted = [None]*len(nodes)
    wanted[0] = set(range(width[0]))
    for idx, pair in enumerate(children):
        if pair is None:
            continue
        left, right = pair
        target = wanted[idx]
        w, x, y = width[idx], width[left], width[right]
        if not w:
            wanted[left] = wanted[right] = target
        elif not x or not y:
            other = min(target-{0})
            kept, dropped = (left, right) if x else (right, left)
            wanted[kept], wanted[dropped] = target-{other}, {other}
        else:
            free = sorted(universe-target)
            wanted[left] = target | set(free[:x-w])
            wanted[right] = target | set(free[x-w:x+y-2*w])

    result = [None]*len(nodes)
    for idx in reversed(range(len(nodes))):
        if children[idx] is None:
            result[idx] = next(iter(wanted[idx]))
        else:
            left, right = children[idx]
            result[idx] = (result[left],result[right])
    return result[0]


def coloring(levels, n, profile, wanted):
    """Recover a literal optimal coloring with a prescribed canonical message."""
    r = len(profile)
    if 0 not in wanted or not profile[len(wanted)-1]:
        raise ValueError("the requested message is unreachable")
    universe = set(range(r))

    def trace(size, p, target):
        split = levels[size][p]
        if split is None:
            return 0
        a, left, b, right = split
        s = len(target)
        u, v = next(instruction for out, cost, instruction in transitions(left, right)
                    if out == s and cost == p[s-1])
        if u == 0 or v == 0:
            other = min(target-{0})
            if u:
                return trace(a, left, target-{other}), flat(levels, b, right, other)
            return flat(levels, a, left, other), trace(b, right, target-{other})
        # Choose two sets meeting exactly in the requested message.
        free = sorted(universe-target)
        left_message = target | set(free[:u-s])
        right_message = target | set(free[u-s:u+v-2*s])
        return trace(a, left, left_message), trace(b, right, right_message)

    return trace(n, profile, set(wanted))


def monochromatic(n, state):
    if n == 1:
        return state
    return monochromatic(n // 2, state), monochromatic(n - n // 2, state)


def solve(n, r, prune=False):
    if type(n) is not int or type(r) is not int or n < 1 or r < 1:
        raise ValueError("n and r must be positive integers")
    if n == 1 or r == 1:
        return {"leaves": n, "states": r, "maximum_minimum_support": n,
                "coloring": monochromatic(n, 0), "method": "boundary"}
    # Short-circuit before shifting by a huge input alphabet size.
    if r >= 2*n.bit_length() or n < (1 << (r//2)) + (1 << ((r+1)//2)):
        tree = (0, 0) if n == 2 else (0, (0, monochromatic(n-2, 1)))
        return {"leaves": n, "states": r, "maximum_minimum_support": 2,
                "coloring": tree, "method": "two-tip threshold"}
    levels = cap_tables(n, r, prune)
    worst = max(levels[n], key=lambda p: p[0])
    return {"leaves": n, "states": r, "maximum_minimum_support": worst[0],
            "coloring": capped_coloring(levels, n, worst),
            "method": "capped profile frontier" if prune else "capped profile enumeration",
            "profiles_at_each_order": [len(level) for level in levels[1:]]}


def result_json(result):
    """Serialize a potentially deep binary tree without a recursion-depth limit."""
    fields = {k: v for k, v in result.items() if k != "coloring"}
    pieces = [json.dumps(fields)[:-1], ', "coloring": ']
    stack = [result["coloring"]]
    while stack:
        item = stack.pop()
        if isinstance(item, tuple):
            left, right = item
            stack.extend(("]", right, ",", left, "["))
        else:
            pieces.append(str(item))
    pieces.append("}")
    return "".join(pieces)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("r", type=int)
    parser.add_argument("--frontier", action="store_true", help="discard dominated child profiles at each order")
    params = parser.parse_args()
    try:
        print(result_json(solve(params.n, params.r, params.frontier)))
    except ValueError as error:
        parser.error(str(error))
