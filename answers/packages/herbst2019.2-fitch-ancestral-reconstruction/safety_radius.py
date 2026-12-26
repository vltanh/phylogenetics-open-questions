"""Exact minimum substitution costs for two kinds of root reconstruction failure.

A leaf is None. A fork is ((left_cost, left_subtree), (right_cost, right_subtree)).
Use nonnegative integers or fractions.Fraction for exact arithmetic.
"""
from math import inf


def safety_radii(tree):
    """Return (cost to lose the true singleton, cost to exclude the true state)."""
    merge = object()
    stack = [tree]
    radii = []
    while stack:
        node = stack.pop()
        if node is None:
            radii.append((inf, inf))
            continue
        if node is merge:
            w, z = stack.pop()
            right_bad, right_out = radii.pop()
            left_bad, left_out = radii.pop()
            bl, el = min(w, left_bad), min(w, left_out)
            br, er = min(z, right_bad), min(z, right_out)
            radii.append((min(el, er, bl + br), min(el + br, bl + er)))
            continue
        (w, left), (z, right) = node
        if w < 0 or z < 0:
            raise ValueError("Substitution costs must be nonnegative")
        stack.extend(((w, z), merge, right, left))
    return radii[0]
