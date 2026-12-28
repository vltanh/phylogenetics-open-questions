#!/usr/bin/env python3
"""Exact earliest-deletion solver and certificate for the affine parameter cone.

Input quantities may be Fraction objects; no floating-point optimization is used.
The algorithm solves only the certified cone. Outside it, it returns the canonical
candidate together with certified_optimal=False.
"""
from fractions import Fraction
from dataclasses import dataclass


@dataclass
class Instance:
    parent: tuple
    leaves: dict
    opening: tuple
    extension: tuple

    def validate(self):
        n = len(self.parent)
        assert len(self.opening) == len(self.extension) == n
        roots = [v for v, p in enumerate(self.parent) if p == -1]
        assert len(roots) == 1
        root = roots[0]
        children = [[] for _ in range(n)]
        for v, p in enumerate(self.parent):
            if p != -1:
                assert 0 <= p < n and p != v
                children[p].append(v)
                assert self.opening[v] >= 0 and self.extension[v] >= 0
        order, seen = [], set()
        def visit(v):
            assert v not in seen
            seen.add(v)
            for w in children[v]:
                visit(w)
            order.append(v)
        visit(root)
        assert len(seen) == n
        assert set(self.leaves) == {v for v in range(n) if not children[v]}
        m = len(next(iter(self.leaves.values())))
        assert all(len(row) == m and all(x in (0, 1) for x in row)
                   for row in self.leaves.values())
        assert all(any(row[i] for row in self.leaves.values()) for i in range(m))
        return root, children, order, m


def edge_statistics(parent, child):
    """Original event semantics: skip absent parent columns, count lost runs."""
    assert len(parent) == len(child)
    active, events, length = False, 0, 0
    for p, c in zip(parent, child):
        assert c <= p
        if not p:
            continue
        if c:
            active = False
        else:
            events += not active
            length += 1
            active = True
    return int(events), length


def score(instance, rows):
    value = Fraction(0)
    for v, p in enumerate(instance.parent):
        if p != -1:
            events, length = edge_statistics(rows[p], rows[v])
            value += instance.opening[v] * events + instance.extension[v] * length
    return value


def solve(instance):
    root, children, order, m = instance.validate()
    n = len(children)
    rows = [None] * n
    for v in order:
        if not children[v]:
            rows[v] = tuple(instance.leaves[v])
        else:
            rows[v] = tuple(int(any(rows[w][i] for w in children[v])) for i in range(m))
    coefficients = []
    for v in range(n):
        incoming = 0 if v == root else instance.extension[v] + instance.opening[v]
        coefficients.append(sum(instance.extension[w] for w in children[v]) - incoming)
    internal = [v for v in range(n) if children[v]]
    certified = all(coefficients[v] >= 0 for v in internal)
    strict = all(coefficients[v] > 0 for v in internal if v != root)
    return {
        "rows": tuple(rows), "cost": score(instance, rows),
        "coefficients": tuple(coefficients), "certified_optimal": certified,
        "certified_unique_rows": certified and strict,
    }


def compare(instance, candidate):
    """Return the exact cost decomposition for an arbitrary feasible extension."""
    result = solve(instance)
    canonical = result["rows"]
    root, children, order, m = instance.validate()
    assert len(candidate) == len(canonical)
    assert all(tuple(candidate[v]) == tuple(row) for v, row in instance.leaves.items())
    assert all(len(row) == m and all(x in (0, 1) for x in row) for row in candidate)
    assert all(c <= a for c_row, a_row in zip(canonical, candidate)
               for c, a in zip(c_row, a_row))
    surplus = tuple(sum(a - c for a, c in zip(ar, cr)) for ar, cr in zip(candidate, canonical))
    slacks = [0] * len(candidate)
    for v, p in enumerate(instance.parent):
        if p != -1:
            da, _ = edge_statistics(candidate[p], candidate[v])
            dc, _ = edge_statistics(canonical[p], canonical[v])
            slacks[v] = da + surplus[v] - dc
            assert slacks[v] >= 0
    unary = sum(c * s for c, s in zip(result["coefficients"], surplus))
    event_part = sum(instance.opening[v] * slacks[v] for v in range(len(candidate)) if v != root)
    difference = score(instance, candidate) - result["cost"]
    assert difference == unary + event_part
    return {"cost_difference": difference, "surplus": surplus,
            "event_slack": tuple(slacks), "unary_part": unary, "event_part": event_part}


if __name__ == "__main__":
    for beta in (Fraction(1, 2), Fraction(1), Fraction(2)):
        data = Instance((-1, 0, 0, 1, 1), {2: (1, 1, 1), 3: (1, 0, 0), 4: (0, 0, 1)},
                        (0, 1, 1, 1, 1), (0, beta, beta, beta, beta))
        solution = solve(data)
        alternative = list(solution["rows"])
        alternative[1] = (1, 1, 1)
        print({"beta": str(beta), "canonical_cost": str(solution["cost"]),
               "certified_optimal": solution["certified_optimal"],
               "unique_rows": solution["certified_unique_rows"],
               "alternative_minus_canonical": str(compare(data, alternative)["cost_difference"])})
