"""Exact rounding and compatibility grouping for pure parsimony haplotyping."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import prod


def unique_rows(matrix):
    rows = tuple(dict.fromkeys(tuple(row) for row in matrix))
    if rows and any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("genotype rows must have equal width")
    if any(type(state) is not int or state not in (0, 1, 2)
           for row in rows for state in row):
        raise ValueError("genotype states must be integers from zero through two")
    return rows


def mate(g, h):
    return tuple(1 - bit if state == 2 else state for state, bit in zip(g, h))


def compatible_haplotype(rows):
    return tuple(int(any(g[j] == 1 for g in rows)) for j in range(len(rows[0])))


def clique(rows):
    return all(not ({g[j] for g in rows} >= {0, 1})
               for j in range(len(rows[0]))) if rows else True


@dataclass(frozen=True)
class MatchingInstance:
    haplotypes: tuple
    forced: frozenset
    families: tuple


def matchings(matrix):
    """Return the haplotype variables and complementary matching constraints."""
    names = {}
    forced = set()
    families = []
    for g in unique_rows(matrix):
        wild = [j for j, value in enumerate(g) if value == 2]
        if not wild:
            forced.add(names.setdefault(g, len(names)))
            continue
        edges = []
        for bits in product((0, 1), repeat=len(wild) - 1):
            h = list(g)
            for j, b in zip(wild, (0, *bits)):
                h[j] = b
            h = tuple(h)
            u = names.setdefault(h, len(names))
            v = names.setdefault(mate(g, h), len(names))
            edges.append((u, v))
        families.append(tuple(edges))
    return MatchingInstance(tuple(names), frozenset(forced), tuple(families))


def checked_lp(instance, x, y):
    """Check a rational certificate for the standard path-pair relaxation."""
    x = tuple(map(Fraction, x))
    y = tuple(tuple(map(Fraction, values)) for values in y)
    if len(x) != len(instance.haplotypes) or not all(0 <= v <= 1 for v in x):
        raise ValueError("invalid haplotype weights")
    if any(x[i] != 1 for i in instance.forced):
        raise ValueError("a forced haplotype must have weight one")
    if len(y) != len(instance.families):
        raise ValueError("one pair-weight family is required per nontrivial row")
    for family, values in zip(instance.families, y):
        if (len(values) != len(family) or sum(values) != 1 or
                any(not 0 <= a <= min(x[u], x[v]) for (u, v), a in zip(family, values))):
            raise ValueError("infeasible pair weights")
    return x


def expected_potential(probabilities, families):
    total = sum(probabilities)
    for family in families:
        total += prod(1 - probabilities[u] * probabilities[v] for u, v in family)
        total += prod((1 - probabilities[u]) * (1 - probabilities[v]) for u, v in family)
    return total


def condition(probabilities, families):
    probabilities = list(probabilities)
    for i, probability in enumerate(probabilities):
        if probability in (0, 1):
            continue
        probabilities[i] = 0
        without = expected_potential(probabilities, families)
        probabilities[i] = 1
        with_vertex = expected_potential(probabilities, families)
        if without <= with_vertex:
            probabilities[i] = 0
    return {i for i, p in enumerate(probabilities) if p}


def repair(selected, families):
    result = set(selected)
    for family in families:
        u, v = min(family, key=lambda edge: sum(i not in result for i in edge))
        result.update((u, v))
    return result


def round_certificate(instance, x, y, scale):
    """Round any feasible rational LP certificate. Its cost bound uses sum(x)."""
    scale = Fraction(scale)
    if scale < 1:
        raise ValueError("scale must be at least one")
    x = checked_lp(instance, x, y)
    probabilities = tuple(min(1, scale * value) for value in x)
    chosen = condition(probabilities, instance.families)
    return {instance.haplotypes[i] for i in repair(chosen, instance.families)}


def check_column_bound(rows, ell):
    if type(ell) is not int or ell < 0:
        raise ValueError("column bound must be a nonnegative integer")
    if rows and any(column.count(2) > ell for column in zip(*rows)):
        raise ValueError("matrix exceeds the column bound")


def largest_clique(rows, ell):
    """Exact maximum genotype clique using overlap of at most ell rows."""
    rows = unique_rows(rows)
    check_column_bound(rows, ell)
    return _largest_clique(rows, ell)


def _largest_clique(rows, ell):
    best = ()
    pending = [rows]
    while pending:
        active = pending.pop()
        if len(active) <= len(best):
            continue
        if len(active) <= ell + 1:
            for size in range(len(active), len(best), -1):
                group = next((g for g in combinations(active, size) if clique(g)), ())
                if group:
                    best = group
                    break
            continue
        for j in range(len(active[0])):
            if {g[j] for g in active} >= {0, 1}:
                pending.append(tuple(g for g in active if g[j] != 1))
                pending.append(tuple(g for g in active if g[j] != 0))
                break
        else:
            best = active
    return best


def group_matrix(matrix, maximum_group, ell=None):
    """Pass ell for the exact clique oracle, or enumerate fixed-size groups."""
    if type(maximum_group) is not int or maximum_group < 1:
        raise ValueError("group size must be a positive integer")
    rows = unique_rows(matrix)
    if ell is not None:
        check_column_bound(rows, ell)
    haplotypes = {g for g in rows if 2 not in g}
    active = [g for g in rows if 2 in g]
    for size in range(min(maximum_group, len(active)), 0, -1):
        while len(active) >= size:
            if ell is None:
                group = next((block for block in combinations(active, size) if clique(block)), ())
            else:
                group = _largest_clique(tuple(active), ell)[:size]
            if len(group) != size:
                break
            h = compatible_haplotype(group)
            haplotypes.add(h)
            haplotypes.update(mate(g, h) for g in group)
            removed = set(group)
            active = [g for g in active if g not in removed]
    return haplotypes
