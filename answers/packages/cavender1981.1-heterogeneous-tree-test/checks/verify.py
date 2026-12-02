"""Exact checks for the detectable and indistinguishable quartets."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
import json

LEAVES = range(4)
PAIRS = tuple(combinations(LEAVES, 2))
MATCHINGS = ((0, 5), (1, 4), (2, 3))
STATES = (-1, 1)
PATTERNS = tuple(product(STATES, repeat=4))

def kernel(fidelity, source, target):
    return (1 + fidelity * source * target) / 2

def tree_law(pendant, edges, leaf_nodes):
    number_of_nodes = len(edges) + 1
    return tuple(
        sum(
            Q(1, 2)
            * prod(kernel(f, u[i], u[j]) for i, j, f in edges)
            * prod(kernel(f, u[at], x) for f, at, x in zip(pendant, leaf_nodes, pattern))
            for u in product(STATES, repeat=number_of_nodes)
        )
        for pattern in PATTERNS
    )

def mixture(weights, laws):
    return tuple(sum(w * p for w, p in zip(weights, values))
                 for values in zip(*laws))

def cycle_law(p, a, b, c, d, g):
    first = tree_law(p, ((0, 1, a), (1, 2, b), (2, 3, c)), LEAVES)
    second = tree_law(p, ((0, 3, d), (3, 2, c), (2, 1, b)), LEAVES)
    return mixture((g, 1-g), (first, second))

def moments(law):
    assert sum(law) == 1 and min(law) > 0
    return tuple(sum(p * prod(pattern[i] for i in selected)
                     for p, pattern in zip(law, PATTERNS))
                 for selected in (*PAIRS, LEAVES))

def cycle_formula(p, a, b, c, d, g):
    ratios = (g*a+(1-g)*d*c*b, g*a*b+(1-g)*d*c, g*a*b*c+(1-g)*d,
              b, b*c, c)
    return (*[p[i]*p[j]*v for (i, j), v in zip(PAIRS, ratios)],
            prod(p)*(g*a*c+(1-g)*b*d))

def score(values):
    return values[-1] - max(min(values[i], values[j]) for i, j in MATCHINGS)

def determinant(rows):
    rows = [list(map(Q, row)) for row in rows]
    result = Q(1)
    for i in range(len(rows)):
        pivot = next(j for j in range(i, len(rows)) if rows[j][i] != 0)
        if pivot != i:
            rows[pivot], rows[i] = rows[i], rows[pivot]
            result = -result
        result *= rows[i][i]
        for j in range(i+1, len(rows)):
            factor = rows[j][i] / rows[i][i]
            rows[j] = [a-factor*b for a, b in zip(rows[j], rows[i])]
    return result

def main():
    margin_args = ((Q(99,100),)*4, Q(99,100), Q(2,5), Q(7,10), Q(99,100), Q(1,6))
    margin = moments(cycle_law(*margin_args))
    assert margin == cycle_formula(*margin_args)
    assert score(margin) == Q(7_181_104_491, 200_000_000_000) > Q(1,30)

    overlap_args = ((Q(1,4),)*4, *([Q(1,2)]*5))
    overlap_law = cycle_law(*overlap_args)
    overlap = moments(overlap_law)
    assert overlap == cycle_formula(*overlap_args)
    assert overlap == tuple(Q(i,j) for i,j in ((5,256),(1,64),(5,256),(1,32),
                                                (1,64),(1,32),(1,1024)))

    numerators = (24683491,204835,28885,249885,657885,28885,592435,13859)
    weights = tuple(Q(a, 26460160) for a in numerators)
    assert sum(weights) == 1 and min(weights) > 0
    tree_laws = [
        tree_law(tuple(Q(9 if i in selected else 1,10) for i in LEAVES),
                 ((0, 1, Q(19,20)),), (0, 0, 1, 1))
        for selected in ((), *PAIRS, LEAVES)
    ]
    assert overlap_law == mixture(weights, tree_laws)
    det = determinant(zip(*[(1, *moments(law)) for law in tree_laws]))
    assert det != 0
    print(json.dumps({
        "detectable_moments": [str(x) for x in margin],
        "detectable_score": str(score(margin)),
        "overlap_moments": [str(x) for x in overlap],
        "overlap_law": [str(x) for x in overlap_law],
        "moment_matrix_determinant": str(det),
    }, indent=2))

if __name__ == "__main__":
    main()
