"""Classify a finite path observation at a fixed level k>=3 (small instances)."""
import itertools
import json
import sys
from collections import Counter, deque


def distances(graph, x, blocked=None):
    seen, todo = {x: 0}, deque([x])
    while todo:
        u = todo.popleft()
        for v in graph[u]:
            if v not in seen and blocked not in ((u, v), (v, u)):
                seen[v] = seen[u] + 1
                todo.append(v)
    return seen


def rank_bound(graph):
    # In subcubic graphs bridge-free components with edges are biconnected.
    kept = [set(row) for row in graph]
    for u, row in enumerate(graph):
        for v in row:
            if u < v and v not in distances(graph, u, (u, v)):
                kept[u].remove(v)
                kept[v].remove(u)
    ranks, seen = [], set()
    for u in range(len(graph)):
        if u not in seen:
            comp = set(distances(kept, u))
            seen |= comp
            ranks.append(sum(len(kept[v]) for v in comp)//2 + 1 - len(comp))
    return max(ranks)


def path_lengths(graph, x, y):
    todo = [(x, frozenset([x]))]
    while todo:
        u, seen = todo.pop()
        if u == y:
            yield len(seen) - 1
        else:
            # Keep only prefixes that can still reach the destination without
            # revisiting an earlier position (polynomial delay).
            allowed = {y}
            queue = [y]
            while queue:
                for w in graph[queue.pop()] - seen - allowed:
                    allowed.add(w)
                    queue.append(w)
            todo.extend((v, seen | {v}) for v in graph[u] & allowed)


def canonical(graph, n):
    # The tiny-instance routine uses permutations, whereas the complexity
    # proof uses Luks's polynomial-time bounded-valence isomorphism test.
    def code(order):
        return tuple(v in graph[u] for u, v in itertools.combinations(order, 2))
    return min(code((*range(n), *p)) for p in itertools.permutations(range(n, len(graph))))


def classify(n, k, mode, rows, exact=False):
    pairs = list(itertools.combinations(range(n), 2))
    if n < 1 or k < 3 or mode not in ('shortest', 'full') or len(rows) != len(pairs):
        raise ValueError('expected n>=1, k>=3, valid mode and upper-triangular rows')
    if any(not row or any(type(v) is not int or v < 1 for v in row) or
           (mode == 'shortest' and len(row) != 1) for row in rows):
        raise ValueError('each pair needs a positive integer list, singleton in shortest mode')
    if n == 1:
        return 0 if exact else 1
    demands = sorted((d, x, y) for (x, y), row in zip(pairs, rows) for d in row)
    finite = set()
    stack = [(0, (demands[0][1],), [set() for _ in range(n)])]
    while stack:
        i, path, graph = stack.pop()
        d, x, y = demands[i]
        closing = len(path) == d
        u = path[-1]
        for v in ([y] if closing else range(n, len(graph)+1)):
            if v in path:
                continue
            fresh = v == len(graph)
            if v not in graph[u] and (len(graph[u]) >= (1 if u < n else 3) or
                    (not fresh and len(graph[v]) >= (1 if v < n else 3))):
                continue
            new = [row.copy() for row in graph]
            if fresh:
                new.append(set())
            new[u].add(v)
            new[v].add(u)
            if not closing:
                stack.append((i, (*path,v), new))
            elif i+1 < len(demands):
                stack.append((i+1,(demands[i+1][1],),new))
            elif rank_bound(new) <= k:
                if mode == 'shortest':
                    fits = all(distances(new,a)[b] == row[0] for (a,b),row in zip(pairs,rows))
                else:
                    fits = all(Counter(path_lengths(new,a,b)) == Counter(row)
                               for (a,b),row in zip(pairs,rows))
                if fits:
                    if any(len(row) == 2 for row in new[n:]):
                        return 'infinite'
                    if not exact or rank_bound(new) == k:
                        finite.add(canonical(new,n))
    return len(finite)


if __name__ == '__main__':
    params = json.load(sys.stdin)
    print(json.dumps(classify(**params)))
