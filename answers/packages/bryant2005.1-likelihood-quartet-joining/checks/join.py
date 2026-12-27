"""Neighbor-joining topology from normalized quartet character likelihoods."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

PAIRS = tuple(combinations(range(4), 2))
PATTERNS = tuple(product((-1, 1), repeat=4))


def selected(table, a, b, c, d):
    order = tuple(sorted((a,b,c,d)))
    first = order[0]
    other = ({a,b} if first in (a,b) else {c,d}) - {first}
    return table[order][order.index(other.pop())-1]


def expansions(order, values):
    for i, value in enumerate(values, 1):
        pair = (order[0],order[i])
        other = tuple(q for q in order if q not in pair)
        yield pair,value
        yield other,value


def distance_weights(distances, scale):
    """Probability triples proportional to the signed quartet contrasts."""
    scale = F(scale)
    if scale < 0:
        raise ValueError("scale must be nonnegative")
    distances = {pair: F(distance) for pair, distance in distances.items()}
    taxa = sorted({x for pair in distances for x in pair})
    if set(distances) != set(combinations(taxa, 2)):
        raise ValueError("one distance for each sorted pair of distinct taxa is required")
    output = {}
    for q in combinations(taxa,4):
        totals = []
        for i in range(1,4):
            pair = (q[0],q[i])
            other = tuple(x for x in q if x not in pair)
            totals.append(distances[pair]+distances[other])
        output[q] = tuple(F(1,3) + scale*(sum(totals)-3*t)/2 for t in totals)
    if any(x < 0 for row in output.values() for x in row):
        raise ValueError("scale too large for nonnegative probability triples")
    return output


def join(taxa, weights):
    """Return the final unrooted triplet of clusters and the selected pairs.

    Quartets are sorted keys. A triple gives support for pairing the first
    taxon with the second, third, and fourth, respectively. All values
    must be nonnegative and sum to one.
    """
    taxa = tuple(taxa)
    if len(taxa) < 3 or any(type(a) is not int for a in taxa) or len(taxa) != len(set(taxa)):
        raise ValueError("at least three distinct integer taxa are required")
    active = sorted(taxa)
    table = {q: tuple(map(F, row)) for q, row in weights.items()}
    if set(table) != set(combinations(active, 4)) or any(
        len(p) != 3 or any(w < 0 for w in p) or sum(p) != 1 for p in table.values()
    ):
        raise ValueError("one probability triple is required per distinct quartet")
    clusters = {a:a for a in active}
    last = max(active)
    scores = dict.fromkeys(combinations(active,2),F(0))

    def apply_score(q, row, sign):
        for pair, support in expansions(q,row):
            scores[pair] += sign*support

    for q, row in table.items():
        apply_score(q,row,1)
    merges = []
    while len(active) > 3:
        a,b = min(scores,key=lambda pair:(-scores[pair],pair))
        rest = [v for v in active if v not in (a,b)]
        last += 1
        new = last
        clusters[new] = (clusters.pop(a),clusters.pop(b))
        merges.append((a,b))

        # Compute the new quartet weights before removing the old entries.
        added = {}
        for r in combinations(rest,3):
            q = (*r,new)
            values = []
            for j in range(1,4):
                other = [x for x in q if x not in (q[0],q[j])]
                side = (q[0],q[j],*other)
                values.append(sum(selected(table, *(rep if x == new else x for x in side))
                                  for rep in (a,b))/2)
            added[q] = tuple(values)

        for r in combinations(rest,3):
            for dropped in (a,b):
                q = tuple(sorted((*r,dropped)))
                apply_score(q,table.pop(q),-1)
        for r in combinations(rest,2):
            q = tuple(sorted((*r,a,b)))
            apply_score(q,table.pop(q),-1)
        del scores[a,b]
        for x in rest:
            del scores[tuple(sorted((x,a)))]
            del scores[tuple(sorted((x,b)))]
            scores[x,new] = F(0)
        table.update(added)
        for q,row in added.items():
            apply_score(q,row,1)
        active = [*rest,new]
    return tuple(clusters[v] for v in active), merges


def cfn_patterns(fidelities, pairing):
    """All 16 probabilities on a binary symmetric quartet."""
    fidelities = tuple(map(F, fidelities))
    pairing = frozenset(pairing)
    if len(fidelities) != 5 or any(not 0 <= x <= 1 for x in fidelities):
        raise ValueError("five fidelities in [0, 1] are required")
    if len(pairing) != 2 or not pairing <= set(range(4)):
        raise ValueError("the pairing must select two quartet indices")
    f = fidelities[:4]
    t = fidelities[4]
    pairs = [(i,j,f[i]*f[j]*(1 if (i in pairing) == (j in pairing) else t))
             for i,j in PAIRS]
    four = prod(f)
    return tuple((1+sum(c*x[i]*x[j] for i,j,c in pairs)+four*prod(x))/16
                 for x in PATTERNS)


def grid_weights(columns, grid):
    """Calculate quartets on one shared rational grid with exact likelihoods."""
    columns = tuple(tuple(column) for column in columns)
    grid = tuple(map(F, grid))
    if not columns or not grid or min(grid) < 0 or max(grid) >= 1:
        raise ValueError("a nonempty binary alignment and grid in [0,1) are required")
    n = len(columns[0])
    if n < 3 or any(len(col) != n or not set(col) <= {-1,1} for col in columns):
        raise ValueError("each column must give one binary symbol per taxon for at least three taxa")
    q_tables = [
        [cfn_patterns(g,(0,p)) for g in product(grid,repeat=5)]
        for p in range(1,4)
    ]
    output = {}
    for q in combinations(range(n),4):
        empirical = Counter(tuple(col[i] for i in q) for col in columns)
        counts = tuple(empirical.get(pattern,0) for pattern in PATTERNS)
        maxima = [max(prod(p**c for p,c in zip(row,counts,strict=True)) for row in tabs)
                  for tabs in q_tables]
        output[q] = tuple(p/sum(maxima) for p in maxima)
    return output
