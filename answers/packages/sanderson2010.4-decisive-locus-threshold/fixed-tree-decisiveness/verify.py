"""Exact finite checks using labelled unrooted trees and complete rival sets."""
from collections import defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
from math import prod


def trees(n):
    result = [[(-1, x) for x in range(3)]]
    for leaf in range(3, n):
        vertex = 1 - leaf
        result = [edges[:i] + edges[i + 1:] + [(a, vertex), (b, vertex), (leaf, vertex)]
                  for edges in result for i, (a, b) in enumerate(edges)]
    return result


def tree_data(edges, n):
    adj = defaultdict(list)
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    distances = {}
    for x in range(n):
        queue = deque([(x, None, 0)])
        while queue:
            u, parent, distance = queue.popleft()
            distances[x, u] = distance
            queue.extend((v, u, distance + 1) for v in adj[u] if v != parent)
    def resolution(a, b, c, d):
        sums = (distances[a, b] + distances[c, d],
                distances[a, c] + distances[b, d],
                distances[a, d] + distances[b, c])
        return sums.index(min(sums))
    splits = set()
    for u, v in edges:
        side = frozenset(x for x in range(n) if distances[x, u] < distances[x, v])
        splits.update((side, frozenset(range(n)) - side))
    labels = tuple(combinations(range(n), 4))
    return tuple(resolution(*q) for q in labels), distances, {s for s in splits if len(s) == 3}


def check_deletions(n, data, labels):
    """Classify every one-missing-leaf-per-row history by its full rival profile."""
    ids = list(range(len(data)))
    matching = []
    for x in range(n):
        observed = [i for i, q in enumerate(labels) if x not in q]
        classes = defaultdict(int)
        for i, (profile, _, _) in enumerate(data):
            key = tuple(profile[j] for j in observed)
            classes[key] |= 1 << i
        matching.append([classes[tuple(data[i][0][j] for j in observed)] for i in ids])
    checks = 0
    for i, (_, d, pendants) in enumerate(data):
        for k in range(1, 5):
            for removed in combinations(range(n), k):
                candidates = (1 << len(data)) - 1
                for x in removed:
                    candidates &= matching[x][i]
                ambiguous = candidates.bit_count() > 1
                pred = (k == 1 or (k == 2 and d[removed] <= 3)
                        or (k == 3 and frozenset(removed) in pendants))
                assert ambiguous == pred, (n, i, removed)
                checks += 1
    return checks


def exact_laws(data, labels):
    n, m = 5, 3
    # Taxon presence probability is 2/3. These integer weights share denominator 3**n.
    rows = []
    for bits in range(1 << n):
        subset = {i for i in range(n) if bits & (1 << i)}
        observed = [j for j, q in enumerate(labels) if set(q) <= subset]
        rivals = sum(1 << (i - 1) for i in range(1, len(data))
                     if all(data[i][0][j] == data[0][0][j] for j in observed))
        rows.append((rivals, 2 ** len(subset)))
    total = 3 ** (n * m)
    direct = sum(prod(r[1] for r in obs) for obs in product(rows, repeat=m)
                 if (obs[0][0] & obs[1][0] & obs[2][0]) == 0)
    ie = 0
    for needed in range(1 << (len(data)-1)):
        one_row = sum(w for rivals, w in rows if (rivals & needed) == needed)
        ie += (-1) ** needed.bit_count() * one_row**m
    assert direct == ie
    return Fraction(direct, total)


def check_repairs(n, data, labels):
    count = 0
    for _, d, pendants in data:
        for q in labels:
            for u in combinations(q, 3):
                if frozenset(u) in pendants:
                    continue
                outsider = next(iter(set(q) - set(u)))
                # On an induced five-tree, c,d form a cherry iff their distances
                # to the three remaining leaves differ by a single constant.
                assert any(len({d[outsider, x] - d[w, x] for x in u}) > 1
                           for w in range(n) if w not in q)
                count += 1
    return count


if __name__ == '__main__':
    total_deletions = total_repairs = 0
    for n in range(5, 8):
        data = [tree_data(edges, n) for edges in trees(n)]
        labels = tuple(combinations(range(n), 4))
        assert len(set(profile for profile, _, _ in data)) == len(data)
        total_deletions += check_deletions(n, data, labels)
        total_repairs += check_repairs(n, data, labels)
        if n == 5:
            print(f"Exact three-locus success for p=2/3 on five taxa: {exact_laws(data, labels)}")
    print(f"{total_deletions:,} comparisons of full rival sets passed.")
    print(f"{total_repairs:,} nonpendant-face repairs have a fifth-taxon witness.")
