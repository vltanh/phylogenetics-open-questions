"""Independent literal Fitch oracle over all small unordered shapes and colors."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import re

from profiles import cap_tables, capped_coloring, coloring, combine, easier, solve, tables


@lru_cache(None)
def shapes(n):
    if n == 1:
        return ("*",)
    result = []
    for a in range(1, n//2+1):
        for i, p in enumerate(shapes(a)):
            for j, q in enumerate(shapes(n-a)):
                if 2*a != n or i <= j:
                    result.append((p, q))
    return tuple(result)


def fitch(tree):
    if isinstance(tree, int):
        return {tree}, int(tree == 0)
    left, left_cost = fitch(tree[0])
    right, right_cost = fitch(tree[1])
    return (left & right) or (left | right), left_cost + right_cost


def fill(shape, colors):
    if shape == "*":
        return next(colors)
    return fill(shape[0], colors), fill(shape[1], colors)


def shape_profile(shape, r):
    if shape == "*":
        return (1,) + (0,)*(r-1)
    return combine(shape_profile(shape[0], r), shape_profile(shape[1], r))


def run():
    num_shapes = 0
    num_colored = 0
    profiles_recovered = 0
    for r, limit in [(1,9), (2,8), (3,7), (4,7), (5,6)]:
        levels = tables(limit, r)
        harder = tables(limit, r, True)
        capped = cap_tables(limit, r)
        capped_front = cap_tables(limit, r, True)
        for n in range(1, limit+1):
            seen = set()
            worst = 0
            seen_caps = set()
            for shape in shapes(n):
                num_shapes += 1
                p = shape_profile(shape, r)
                seen.add(p)
                minimum = n+1
                actual_caps = [n+1]*r
                for colors in product(range(r), repeat=n):
                    tree = fill(shape, iter(colors))
                    message, cost = fitch(tree)
                    num_colored += 1
                    if 0 in message:
                        for i in range(len(message)-1, r):
                            actual_caps[i] = min(actual_caps[i], cost)
                        assert any(0 < v <= cost for v in p[:len(message)])
                    if message == {0}:
                        minimum = min(minimum, cost)
                assert p[0] == minimum
                assert tuple(actual_caps) == tuple(min(z for z in p[:i] if z) for i in range(1,r+1))
                seen_caps.add(tuple(actual_caps))
                worst = max(worst, minimum)
            assert seen == set(levels[n])
            assert seen_caps == set(capped[n])
            assert set(capped_front[n]).issubset(seen_caps)
            assert max(p[0] for p in capped_front[n]) == worst
            for cap_profile in seen_caps:
                for budget, support in enumerate(cap_profile, 1):
                    message, cost = fitch(capped_coloring(capped, n, cap_profile, budget))
                    assert 0 in message and len(message) <= budget and cost == support
            assert worst == max(p[0] for p in levels[n])
            assert set(harder[n]).issubset(seen)
            assert all(any(easier(p, q) for q in harder[n]) for p in seen)
            for use_frontier in (False, True):
                actual = solve(n, r, use_frontier)
                assert actual["maximum_minimum_support"] == worst
                assert fitch(actual["coloring"]) == ({0}, worst)
            for p in seen:
                for i, cost in enumerate(p):
                    if cost:
                        target = set(range(i+1))
                        tree = coloring(levels, n, p, target)
                        assert fitch(tree) == (target, cost)
                        profiles_recovered += 1
    huge = solve(100, 10**100)
    assert fitch(huge["coloring"]) == ({0}, 2)
    print(f"{num_shapes} rooted tree shapes across alphabet sizes; {num_colored} literal colorings")
    print(f"{profiles_recovered} reachable profile coordinates reconstructed and scored")


def check_paper_table():
    orders = (8, 16, 32, 64, 96)
    rows = re.findall(r"^([2-8])&([\d&]+)\\\\", Path(__file__).with_name("paper.tex").read_text(), re.M)
    assert len(rows) == 7
    for states, entries in rows:
        r = int(states)
        reported = tuple(map(int, entries.split("&")))
        table = cap_tables(max(orders), r)
        computed = tuple(max(p[0] for p in table[n]) for n in orders)
        boundary = 2**(r//2) + 2**((r+1)//2)
        assert (*computed, boundary) == reported, (r, computed, reported)
    print("All 35 manuscript maxima checked against unpruned capped tables.")


if __name__ == "__main__":
    run()
    check_paper_table()
