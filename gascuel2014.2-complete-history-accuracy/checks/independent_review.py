#!/usr/bin/env python3
"""Independent checks of complete-vertex-state MAP accuracy.

The finite checker enumerates genuine assignments at EVERY vertex, for each
root state, and maximizes their joint masses separately for each observed leaf
pattern. It does not use Fitch sets, parsimony scores, or the proposed recurrence
to calculate the probability being checked. The separate Decimal calculations
are numerical asymptotic diagnostics, not proofs of a limit or Lean verification.

Only the Python standard library is required. This script prints JSON and does
not create or modify package files. Default: all unordered rooted binary tree
shapes with at most eight leaves and seven rational edge-flip probabilities.
"""

from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import cache
import json


# A leaf is None; an internal vertex is a pair of child shapes.
@cache
def shapes(leaves: int) -> tuple:
    if leaves == 1:
        return (None,)
    out = []
    for left_count in range(1, leaves // 2 + 1):
        right_count = leaves - left_count
        for left in shapes(left_count):
            for right in shapes(right_count):
                if left_count == right_count and repr(left) > repr(right):
                    continue
                out.append((left, right))
    assert len(out) == len(set(out))
    return tuple(out)


def graph(shape):
    """Preorder vertex IDs, all directed edges, and observed leaf IDs."""
    edges, leaves = [], []
    vertex_count = 0

    def visit(subtree):
        nonlocal vertex_count
        vertex = vertex_count
        vertex_count += 1
        if subtree is None:
            leaves.append(vertex)
        else:
            for child in subtree:
                descendant = visit(child)
                edges.append((vertex, descendant))
        return vertex

    assert visit(shape) == 0
    assert vertex_count == 2 * len(leaves) - 1
    assert len(edges) == 2 * len(leaves) - 2
    return vertex_count, edges, leaves


def full_assignment_tables(shape):
    """Count flip numbers among all histories, grouped by observed leaves.

    Both root-conditioned experiments are enumerated. A uniform root is applied
    later by the factor 1/2. Internal states, including the root for n>=2, are
    the hidden variables to be recovered jointly.
    """
    vertex_count, edges, leaves = graph(shape)
    edge_count = len(edges)
    by_observation = [[0] * (edge_count + 1) for _ in range(1 << len(leaves))]
    by_root = [[0] * (edge_count + 1) for _ in range(2)]
    for root in range(2):
        for remainder in range(1 << (vertex_count - 1)):
            assignment = (remainder << 1) | root
            flips = sum(((assignment >> u) ^ (assignment >> v)) & 1
                        for u, v in edges)
            observation = sum(((assignment >> v) & 1) << j
                              for j, v in enumerate(leaves))
            by_observation[observation][flips] += 1
            by_root[root][flips] += 1
    assert sum(map(sum, by_observation)) == 1 << vertex_count
    assert all(sum(row) == 1 << (vertex_count - len(leaves))
               for row in by_observation)
    return edge_count, by_observation, by_root, 1 << vertex_count


def enumerated_map_accuracy(edge_count, observations, roots, p):
    """Sum maxima of actual joint masses, using exact rational arithmetic."""
    a, b = p.numerator, p.denominator
    masses = [a**k * (b-a)**(edge_count-k) for k in range(edge_count + 1)]
    conditional_denominator = b**edge_count
    for root_counts in roots:
        assert sum(count * mass for count, mass in zip(root_counts, masses)) == \
            conditional_denominator
    maximum_sum = 0
    tied_observations = 0
    for row in observations:
        # A MAP decision chooses one history, not all histories tied at the max.
        maximum = max(mass for count, mass in zip(row, masses) if count)
        maximum_sum += maximum
        number_of_maximizers = sum(count for count, mass in zip(row, masses)
                                   if mass == maximum)
        tied_observations += number_of_maximizers > 1 and maximum > 0
    value = Fraction(maximum_sum, 2 * conditional_denominator)
    assert 0 <= value <= 1
    return value, tied_observations


def proposed_recurrence(n, p):
    """Candidate formula; deliberately separate from the enumeration above."""
    if n == 1:
        return Fraction(1)
    older, previous = Fraction(1), 1-p
    for _ in range(3, n+1):
        older, previous = previous, (1-p)**2 * previous + 2*p*(1-p)**3 * older
    return previous


def finite_checks(max_leaves):
    parameters = tuple(map(Fraction, ("0", "1/100", "1/20", "1/10",
                                     "1/5", "1/3", "1/2")))
    tree_count = histories = comparisons = ties = 0
    counts = {}
    for n in range(1, max_leaves+1):
        counts[str(n)] = len(shapes(n))
        first = {}
        for shape in shapes(n):
            edge_count, observations, roots, number = full_assignment_tables(shape)
            histories += number
            tree_count += 1
            for p in parameters:
                actual, tied = enumerated_map_accuracy(edge_count, observations, roots, p)
                expected = proposed_recurrence(n, p)
                assert actual == expected, (n, repr(shape), str(p), str(actual), str(expected))
                if p in first:
                    assert actual == first[p]
                else:
                    first[p] = actual
                comparisons += 1
                ties += tied
    known_counts = [1, 1, 1, 2, 3, 6, 11, 23]
    for n in range(1, min(max_leaves, 8)+1):
        assert counts[str(n)] == known_counts[n-1]
    return {
        "status": "passed",
        "all_rooted_unordered_shapes_by_leaf_count": counts,
        "tree_shapes": tree_count,
        "full_vertex_assignments": histories,
        "rational_parameters": list(map(str, parameters)),
        "exact_map_recurrence_comparisons": comparisons,
        "positive_mass_tied_observations_checked": ties,
        "enumerator_uses_fitch_or_score_recurrence": False,
    }


def decimal_closed_form(n, p):
    if n == 1:
        return Decimal(1)
    one = Decimal(1)
    a, b = (one-p)**2, 2*p*(one-p)**3
    discriminant = (a*a + 4*b).sqrt()
    large, small = (a+discriminant)/2, (a-discriminant)/2
    weight = (one-p-small)/discriminant
    return weight*large**(n-1) + (one-weight)*small**(n-1)


def window_diagnostics():
    """Finite high-precision checks; no universal asymptotic claim is tested."""
    with localcontext() as ctx:
        ctx.prec = 90
        ctx.Emax = 999999999999999999
        ctx.Emin = -999999999999999999
        # Verify the closed form against direct Decimal recursion first.
        comparisons = 0
        for text in ("0.01", "0.1", "0.25", "0.5"):
            p = Decimal(text)
            older, previous = Decimal(1), 1-p
            for n in range(3, 101):
                older, previous = previous, (1-p)**2*previous + 2*p*(1-p)**3*older
                closed = decimal_closed_form(n, p)
                assert abs(closed-previous) <= Decimal("1e-80") * previous
                comparisons += 1

        rows = []
        for lam in map(Decimal, ("0.0625", "0.25", "1", "4")):
            target = (-5*lam).exp()
            sequence = []
            for n in (100, 10000, 1000000, 100000000, 10000000000, 1000000000000):
                p = (lam/Decimal(n)).sqrt()
                actual = decimal_closed_form(n, p)
                log_error = actual.ln() + 5*lam
                sequence.append({"leaves": n, "edge_flip_probability": str(p),
                                 "accuracy": str(actual),
                                 "log_accuracy_plus_5lambda": str(log_error)})
            assert abs(Decimal(sequence[-1]["log_accuracy_plus_5lambda"])) < Decimal("0.001")
            rows.append({"lambda": str(lam), "predicted_limit": str(target),
                         "finite_evaluations": sequence})
    return {
        "status": "passed numerical diagnostics only",
        "decimal_precision": 90,
        "closed_form_vs_direct_recurrence_cases": comparisons,
        "critical_window": rows,
        "proves_limit": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-leaves", type=int, default=8)
    parser.add_argument("--compact", action="store_true",
                        help="Omit the lengthy high-precision evaluation table from stdout.")
    args = parser.parse_args()
    if not 1 <= args.max_leaves <= 10:
        parser.error("--max-leaves must lie between 1 and 10; runtime grows exponentially")
    finite = finite_checks(args.max_leaves)
    asymptotic = window_diagnostics()
    if args.compact:
        asymptotic["critical_window"] = [
            {"lambda": row["lambda"], "predicted_limit": row["predicted_limit"],
             "last_log_error": row["finite_evaluations"][-1]["log_accuracy_plus_5lambda"]}
            for row in asymptotic["critical_window"]]
    print(json.dumps({"finite_exact_checks": finite,
                      "asymptotic_numerical_diagnostics": asymptotic,
                      "lean_compiled": False}, indent=2))


if __name__ == "__main__":
    main()
