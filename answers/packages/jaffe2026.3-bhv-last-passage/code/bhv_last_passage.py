"""Normal folds and finite localization bounds for a fixed BHV trifurcation."""

from math import exp, expm1, inf, isfinite
from fractions import Fraction


def resolving_clades(children):
    """The three competing clades of an unresolved three-child vertex."""
    a, b, c = map(frozenset, children)
    if not a or not b or not c or a & b or a & c or b & c:
        raise ValueError("three disjoint nonempty child blocks are required")
    return (a | b, a | c, b | c)


def folded_scores(tree, resolutions):
    """Only the three resolving clade lengths are needed for normal folds."""
    resolutions = tuple(resolutions)
    if len(resolutions) != 3 or len(set(resolutions)) != 3:
        raise ValueError("expected three distinct resolving clades")
    edge_lengths = tuple(tree.get(edge, 0) for edge in resolutions)
    if any(not 0 <= x < inf for x in edge_lengths):
        raise ValueError("expected finite nonnegative resolving clade lengths")
    if sum(x > 0 for x in edge_lengths) > 1:
        raise ValueError("incompatible resolving clades cannot have positive lengths")
    total = sum(edge_lengths)
    return tuple(2*x-total for x in edge_lengths)


def folded_walk(trees, resolutions):
    resolutions = tuple(resolutions)
    totals = (0, 0, 0)
    for tree in trees:
        totals = tuple(a+b for a,b in zip(totals, folded_scores(tree, resolutions)))
        yield totals


def localization_bound(n, support_radius, sigma_radius):
    """Evaluate the localization bound at or after n in floating point."""
    if n < 1 or not isfinite(support_radius) or support_radius < 0 or not sigma_radius > 0:
        raise ValueError("expected positive n and face margin and a finite nonnegative support radius")
    if not support_radius or sigma_radius == inf or sigma_radius > support_radius:
        return 0.0
    beta = (sigma_radius / support_radius)**2 / 8
    if not beta or n * beta < 4:
        return 1.0
    return min(1.0, exp(-beta*n) / (-expm1(-beta)))


def counterexample_w1_bounds():
    """Exact sufficient bounds for the finite-prefix witness in the paper."""
    mass_foreign = Fraction(1,100)
    max_good_foreign = 12
    foreign_repeats = 200
    book_rounds = 3
    prefix_size = foreign_repeats + 3*book_rounds
    return {
        "population_distance_upper": mass_foreign*max_good_foreign,
        "sample_distance_upper": Fraction(3*book_rounds,prefix_size)*max_good_foreign,
        "prefix_size": prefix_size,
        "folded_last_crossing": foreign_repeats+1,
        "future_upcrossing_upper": 3*Fraction(1,2)**book_rounds,
    }
