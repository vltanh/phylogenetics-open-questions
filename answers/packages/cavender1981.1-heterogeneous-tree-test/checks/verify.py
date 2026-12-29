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

def redraw(m, f, x, y):
    return (1 + (f*x + (1-f)*m)*y) / 2


def biased_tree(root, t, means, p, internal=None):
    if internal is None:
        internal = root
    return tuple(
        sum((1 + root*u)/2 * redraw(internal, t, u, v) *
            prod(redraw(m, f, h, y)
                 for m, f, h, y in zip(means, p, (u, u, v, v), pattern))
            for u, v in product(STATES, repeat=2))
        for pattern in PATTERNS
    )


def check_stationary():
    for m in map(Q, (-1, "-3/5", 0, "1/3", 1)):
        for p in ((Q(1), Q(0), Q(1, 2), Q(4, 5)),
                  (Q(1, 7), Q(3, 5), Q(1, 3), Q(5, 6))):
            for t in map(Q, (0, "2/5", 1)):
                law = biased_tree(m, t, (m,)*4, p)
                assert sum(law) == 1 and min(law) >= 0
                for i, j in ((0, 1), (2, 3)):
                    a, b, c, d = p[i:] + p[:i]
                    A = a*b + (1-a)*(1-b)*m*m
                    B, D = a*(1-b)+b*(1-a), c*(1-d)+d*(1-c)
                    diff = (1-m*m)*((1-c)*(1-d)*(A+B*m*m) + D*(A+B*m*m*(1-t)))
                    terms = [w*(x[i]*x[j] - prod(x)) for w, x in zip(law, PATTERNS)]
                    assert sum(terms) == diff >= 0
                    assert sum(terms[1:-1]) == diff


def check_drift(target):
    d = Q(1, 100000)
    cols = [biased_tree(Q(0), Q(1, 2), tuple((1-d)*x for x in z), (d,)*4)
            for z in PATTERNS]
    check_weights(cols, target)
    cols = [biased_tree(1-d, 1-d, (d-1,)*4,
                        tuple(1-d if x == 1 else d for x in z), internal=d-1)
            for z in PATTERNS]
    check_weights(cols, target)


def check_weights(cols, target):
    assert all(min(col) > 0 and sum(col) == 1 for col in cols)
    det = determinant(zip(*cols))
    assert det != 0
    weights = tuple(determinant(zip(*(cols[:i]+[target]+cols[i+1:])))/det
                    for i in range(len(cols)))
    assert sum(weights) == 1 and min(weights) > 0
    assert mixture(weights, cols) == target


def main():
    margin_args = ((Q(99,100),)*4, Q(99,100), Q(2,5), Q(7,10), Q(99,100), Q(1,6))
    check_stationary()
    detectable_law = cycle_law(*margin_args)
    check_drift(detectable_law)
    margin = moments(detectable_law)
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
