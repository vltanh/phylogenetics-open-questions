#!/usr/bin/env python3
"""Exact Boolean implementation and independent boundary-support checks.

A row mask records the positive entries of a transition matrix. No floating-point
arithmetic is used. The theorem applies to all nonnegative weights with that mask.
"""
from itertools import product


def initial(q):
    return {(a, s) for a in range(q) for s in range(1 << q) if not (s >> a) & 1}


def step(rows, degree, positions):
    q = len(rows)
    out = set()
    for a in range(q):
        masks = {
            sum(1 << j for j in range(q) if rows[j] & ~s == 0)
            for c, s in positions if (rows[a] >> c) & 1
        }
        covers = {0}
        for _ in range(degree):
            covers = {x | y for x in covers for y in masks}
        for s in range(1 << q):
            if any(s & ~cover == 0 for cover in covers):
                out.add((a, s))
    return out


def decide(rows, degree):
    """Return (equal_supports_eventually, first_equal_depth, stable_positions)."""
    q = len(rows)
    positions = initial(q)
    first_equal = None
    for depth in range(len(positions) + 1):
        common = not any((a, 1 << j) in positions for a in range(q) for j in range(q))
        if common and first_equal is None:
            first_equal = depth
        following = step(rows, degree, positions)
        assert following <= positions
        if following == positions:
            return first_equal is not None, first_equal, positions
        positions = following
    raise AssertionError("proved stabilization bound violated")


def boundary_supports(rows, degree, depth):
    """Independent direct recurrence on actual possible-root support sets."""
    q = len(rows)
    supports = {1 << a for a in range(q)}
    for _ in range(depth):
        pre = {sum(1 << a for a in range(q) if rows[a] & s) for s in supports}
        supports = set()
        for parts in product(pre, repeat=degree):
            mask = (1 << q) - 1
            for part in parts:
                mask &= part
            supports.add(mask)
    return supports



def local_certificate(rows, degree, positions):
    """Choose local witnesses so a negative certificate can be checked without search."""
    q = len(rows)
    rules = []
    for a in range(q):
        candidates = [((c, s), sum(1 << j for j in range(q) if rows[j] & ~s == 0))
                      for c, s in sorted(positions) if (rows[a] >> c) & 1]
        covers = {0: []}
        for _ in range(degree):
            following = {}
            for mask, choices in covers.items():
                for position, covered in candidates:
                    following.setdefault(mask | covered, choices + [position])
            covers = following
        for root, forbidden in sorted(positions):
            if root != a:
                continue
            choices = next(choices for mask, choices in covers.items() if forbidden & ~mask == 0)
            rules.append({"root": a, "forbidden_mask": forbidden,
                          "children": [{"state": c, "forbidden_mask": s} for c, s in choices]})
    return rules


def verify_local_certificate(rows, degree, positions, rules):
    """Check the finite obstruction in time polynomial in the explicit certificate."""
    q = len(rows)
    assert all(0 <= a < q and 0 <= s < (1 << q) and not ((s >> a) & 1)
               for a, s in positions)
    by_position = {(rule["root"], rule["forbidden_mask"]): rule for rule in rules}
    assert set(by_position) == positions
    assert any((a, 1 << j) in positions for a in range(q) for j in range(q))
    for (a, forbidden), rule in by_position.items():
        children = [(item["state"], item["forbidden_mask"]) for item in rule["children"]]
        assert len(children) == degree
        assert all((c, s) in positions and ((rows[a] >> c) & 1) for c, s in children)
        assert all(any(rows[j] & ~s == 0 for _, s in children)
                   for j in range(q) if (forbidden >> j) & 1)
    return True


def check():
    checked = 0
    for q in range(1, 4):
        for rows in product(range(1, 1 << q), repeat=q):
            for degree in range(1, 4):
                positions = initial(q)
                for depth in range(4):
                    supports = boundary_supports(rows, degree, depth)
                    expected = {
                        (a, s) for a in range(q) for s in range(1 << q)
                        if any((mask >> a) & 1 and mask & s == 0 for mask in supports)
                    }
                    assert positions == expected, (rows, degree, depth)
                    positions = step(rows, degree, positions)
                decide(rows, degree)
                checked += 1
    for q in range(2, 7):
        rows = tuple(((1 << q) - 1) ^ (1 << a) for a in range(q))
        for degree in range(1, q + 1):
            answer, height, _ = decide(rows, degree)
            assert answer == (q >= degree + 2)
            if answer:
                assert height == 2
    print(f"Checked {checked} channels/degrees against direct boundary supports through depth 3.")
    print("Proper-colouring checks: common support at depth 2 iff q >= degree + 2 (q <= 6).")


if __name__ == "__main__":
    check()
