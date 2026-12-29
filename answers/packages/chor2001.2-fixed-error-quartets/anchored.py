"""Exact optimization and reductions for unit quartet votes with two common anchors."""

from functools import cache
from itertools import combinations, product
from fractions import Fraction

# A vote (a,b,-1/0/+1) requests rank(a) < / = / > rank(b), respectively.


def optimum(votes):
    """First-block subset DP for weak orders; independent components can be combined."""
    adj = {}
    for a, b, _ in votes:
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    unseen = set(adj)
    result = 0
    rank = {}
    while unseen:
        frontier = [next(iter(unseen))]
        component = set(frontier)
        while frontier:
            for v in adj[frontier.pop()] - component:
                component.add(v)
                frontier.append(v)
        unseen -= component
        labels = sorted(component, key=repr)
        idx = {v: 1 << i for i, v in enumerate(labels)}
        rows = [(idx[a], idx[b], kind) for a, b, kind in votes if a in idx]

        @cache
        def dp(mask):
            if not mask:
                return 0, 0
            best = (-1, 0)
            first = mask
            while first:
                rest = mask ^ first
                local = sum((bool(first & a and first & b) if k == 0 else
                             bool(first & a and rest & b) if k == -1 else
                             bool(first & b and rest & a)) for a, b, k in rows)
                best = max(best, (local + dp(rest)[0], first))
                first = (first - 1) & mask
            return best

        mask = (1 << len(labels)) - 1
        result += dp(mask)[0]
        pos = 0
        while mask:
            first = dp(mask)[1]
            for i, a in enumerate(labels):
                if first & (1 << i):
                    rank[a] = pos
            pos += 1
            mask ^= first
        dp.cache_clear()
    assert sum((rank[a] > rank[b]) - (rank[a] < rank[b]) == k for a, b, k in votes) == result
    return result, rank


def cover_instance(vertices, edges, limit):
    """Karp's split-vertex construction with a strict request for each arc."""
    votes = [((v, 'i'), (v, 'o'), -1) for v in vertices]
    for u, v in edges:
        votes.extend([((u, 'o'), (v, 'i'), -1), ((v, 'o'), (u, 'i'), -1)])
    return votes, len(votes) - limit


def find_block(target):
    """Finite search for a constant depending only on the prescribed target fraction."""
    if not Fraction(1, 3) < target < 1:
        raise ValueError('the target fraction must lie strictly between 1/3 and 1')
    size = 2
    while True:
        pairs = list(combinations(range(size), 2))
        for kinds in product((-1, 0, 1), repeat=len(pairs)):
            rows = [(a, b, k) for (a, b), k in zip(pairs, kinds)]
            score = optimum(rows)[0]
            if score < target * len(rows):
                return rows, score
        size += 1


def fixed_fraction(votes, cutoff, target, block, block_score):
    """Map Opt >= cutoff to Opt' >= target * m'. The block optimum is certified."""
    if not 0 <= cutoff <= len(votes) or not Fraction(1, 3) < target < 1:
        raise ValueError('invalid score cutoff or target')
    p, q = target.numerator, target.denominator
    e, d = q-p, p*len(block) - q*block_score
    if d <= 0:
        raise ValueError('the padding block must have agreement strictly below target')
    out = []
    def append_group(tag, i, group):
        out.extend([((tag, i, a), (tag, i, b), k) for a, b, k in group])
    for i in range(e*d):
        append_group('original', i, votes)
    for i in range(d*p*len(votes)):
        append_group('good', i, [(0, 1, -1)])
    for i in range(e*q*cutoff):
        append_group('bad', i, block)
    return out
