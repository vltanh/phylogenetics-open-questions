"""Exact weighted quartet-to-betweenness projection on caterpillar leaf orders."""

from collections import defaultdict


def project(rows):
    """Rows are (a,b,c,d,weight) for ab|cd; labels are distinct integer taxon IDs."""
    loads = defaultdict(lambda: [0, 0, 0])
    mass = 0
    for a, b, c, d, weight in rows:
        if len({a, b, c, d}) != 4 or weight < 0 or not isinstance(weight, int):
            raise ValueError("expected four distinct labels and a nonnegative integer weight")
        mass += weight
        for v, i, j in ((a,c,d), (b,c,d), (c,a,b), (d,a,b)):
            triple = tuple(sorted((v, i, j)))
            loads[triple][triple.index(v)] += weight
    return mass, dict(loads)


def middle_weights(loads):
    return {t: tuple(max(w) - x for x in w) for t, w in loads.items()}


def constant_scores(loads):
    """Every possible caterpillar scores the baseline iff this is true."""
    return all(x == y == z for x, y, z in loads.values())


def best_order(taxa, rows):
    """Find an optimal caterpillar order and its quartet score by subset DP."""
    taxa = tuple(taxa)
    mask = {x: 1 << i for i, x in enumerate(taxa)}
    if len(mask) != len(taxa):
        raise ValueError("taxa must be distinct")
    mass, loads = project(rows)
    middle = middle_weights(loads)
    terms = {x: [] for x in taxa}
    for t, weights in middle.items():
        if not all(v in mask for v in t):
            raise ValueError("row contains an unknown taxon")
        for i, weight in enumerate(weights):
            if weight:
                a, b = (mask[x] for x in t if x != t[i])
                terms[t[i]].append((a, b, weight))
    full = (1 << len(taxa)) - 1
    dp = [0] * (full + 1)
    end = [-1] * (full + 1)
    for subset in range(1, full + 1):
        for i, v in enumerate(taxa):
            if subset & mask[v]:
                prefix = subset ^ mask[v]
                gain = sum(w for a,b,w in terms[v] if bool(prefix & a) != bool(prefix & b))
                value = dp[prefix] + gain
                if end[subset] < 0 or value > dp[subset]:
                    dp[subset], end[subset] = value, i
    order = []
    subset = full
    while subset:
        last = taxa[end[subset]]
        order.append(last)
        subset ^= mask[last]
    quartet_score = (2*mass + dp[full] - sum(map(max, loads.values()))) // 2
    return tuple(reversed(order)), quartet_score


def six_votes():
    """The round-robin 1-factorization of K6, with each disjoint pair of its edges a vote."""
    foursets = []
    for i in range(5):
        f = ((5,i), ((i+1)%5,(i-1)%5), ((i+2)%5,(i-2)%5))
        for j, k in ((0,1), (1,2), (0,2)):
            foursets.append((*f[j], *f[k], 1))
    return foursets
