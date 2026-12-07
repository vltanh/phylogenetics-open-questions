"""Exact distances, separation certificates and posterior decoding for AMA."""

from fractions import Fraction
from itertools import combinations


def shape(left, right, match):
    n, m = len(left), len(right)
    if len(match) != n or any(len(row) != m for row in match):
        raise ValueError('Match weights must have one row and column per gap weight.')
    return n, m


def features(matching, n, m):
    used_left = {i for i,_ in matching}
    used_right = {j for _,j in matching}
    return matching, set(range(n))-used_left, set(range(m))-used_right


def distance(a, b, left, right, match):
    """Half the weighted symmetric difference, in the original AMA units."""
    n, m = shape(left, right, match)
    ma, la, ra = features(a,n,m)
    mb, lb, rb = features(b,n,m)
    total = (sum(match[i][j] for i,j in ma ^ mb) + sum(left[i] for i in la ^ lb)
             + sum(right[j] for j in ra ^ rb))
    return Fraction(total,2)


def better(current, trial):
    if trial is not None and (current is None or trial[0] < current[0]):
        return trial
    return current


def margin(left, right, match, *, with_path=True):
    """Return the least distance and an ordered list of alternating edges.

    The value-only mode uses linear working space in the right row. The
    least-distance interpretation assumes nonnegative feature weights or the
    corresponding singleton case. Inputs are integers or exact rationals.
    """
    n, m = shape(left,right,match)
    if n == 0 or m == 0:
        return None, ()
    column = [None]*m
    predecessor = {}
    best = None

    for i in range(n):
        row = None
        for j in range(m):
            at_left = (0,i,j)
            at_right = (1,i,j)
            first = better((right[j],None), column[j])
            second = better((left[i],None), row)
            left_path = (first[0]+match[i][j], at_left)
            right_path = (second[0]+match[i][j], at_right)
            if with_path:
                predecessor[at_left], predecessor[at_right] = first[1], second[1]
            best = better(best,(left_path[0]+left[i],at_left))
            best = better(best,(right_path[0]+right[j],at_right))
            row = better(row,left_path)
            column[j] = better(column[j],right_path)

    total, state = best
    if not with_path:
        return Fraction(total, 2), ()
    path = []
    while state is not None:
        _,i,j = state
        path.append((i,j))
        state = predecessor[state]
    return Fraction(total,2), tuple(reversed(path))


def is_metric(left, right, match):
    n,m = shape(left,right,match)
    if n == 0 or m == 0:
        return True
    if n == m == 1:
        return left[0] + right[0] + match[0][0] > 0
    if n == 1:
        spokes = (left[0], *(right[j]+match[0][j] for j in range(m)))
        return all(w >= 0 for w in spokes) and sum(w == 0 for w in spokes) <= 1
    if m == 1:
        spokes = (right[0], *(left[i]+match[i][0] for i in range(n)))
        return all(w >= 0 for w in spokes) and sum(w == 0 for w in spokes) <= 1
    if min(*left,*right,*(w for row in match for w in row)) < 0:
        return False
    value,_ = margin(left,right,match,with_path=False)
    return value > 0


def decode(left, right, match, probability):
    """Choose a Bayes-optimal monotone matching from pair match marginals."""
    n,m = shape(left,right,match)
    if len(probability) != n or any(len(row) != m for row in probability):
        raise ValueError('Match marginals must have the same dimensions as match weights.')
    gap_left = [1-sum(row) for row in probability]
    gap_right = [1-sum(probability[i][j] for i in range(n)) for j in range(m)]
    values = [[0]*(m+1) for _ in range(n+1)]
    predecessor = {}
    for i in range(1,n+1):
        for j in range(1,m+1):
            gain = (match[i-1][j-1]*(2*probability[i-1][j-1]-1)
                    -left[i-1]*(2*gap_left[i-1]-1) -right[j-1]*(2*gap_right[j-1]-1))
            choices = [(values[i-1][j],(i-1,j)), (values[i][j-1],(i,j-1)),
                       (values[i-1][j-1]+gain,(i-1,j-1))]
            values[i][j], predecessor[i,j] = max(choices)
    output = set()
    i,j = n,m
    while i and j:
        row,col = predecessor[i,j]
        if row == i-1 and col == j-1:
            output.add((row,col))
        i,j = row,col
    return frozenset(output)


def matchings(n,m):
    for k in range(min(n,m)+1):
        for a in combinations(range(n),k):
            for b in combinations(range(m),k):
                yield frozenset(zip(a,b))
