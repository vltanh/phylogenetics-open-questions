"""Least feasible min-ultrametric depths with interval, fan and triple constraints."""
from itertools import combinations, product


def close(n, initial, incident, rule_count):
    owner = list(range(n))
    members = [[v] for v in range(n)]
    queue = list(initial)
    fired = [False] * rule_count
    while queue:
        x, y = queue.pop()
        a, b = owner[x], owner[y]
        if a == b:
            continue
        if len(members[a]) < len(members[b]):
            a, b = b, a
        small = members[b]
        members[b] = []
        for v in small:
            owner[v] = a
        members[a].extend(small)
        for v in small:
            for u, idx, target in incident[v]:
                if owner[u] == a and not fired[idx]:
                    fired[idx] = True
                    queue.append(target)
    return owner


def propagate(n, horizon, triples=(), fans=(), intervals=()):
    """Return the least symmetric depth matrix, or None. Domain is 0,...,horizon."""
    if n < 2 or horizon < 0:
        raise ValueError("need n >= 2 and horizon >= 0")
    triples, fans, intervals = list(triples), list(fans), list(intervals)
    for obs in triples + fans:
        if len(obs) != 3 or len(set(obs)) != 3 or not all(0 <= i < n for i in obs):
            raise ValueError("malformed triple or fan")
    for a,b,lo,hi in intervals:
        if a == b or not (0 <= a < n and 0 <= b < n and 0 <= lo <= hi <= horizon):
            raise ValueError("malformed closed interval")

    implications = []
    for a,b,c in triples:
        implications.extend([((a,c),(b,c)),((b,c),(a,c))])
    for a,b,c in fans:
        p,q,r = (a,b),(b,c),(a,c)
        implications.extend([(p,q),(q,r),(r,p)])
    incident = [[] for _ in range(n)]
    for idx, ((x,y),target) in enumerate(implications):
        incident[x].append((y,idx,target))
        incident[y].append((x,idx,target))

    prev = [0]*n
    matrix = [[horizon if i != j else horizon+1 for j in range(n)] for i in range(n)]
    for h in range(1,horizon+2):
        seeds = [(a,b) for a,b,lo,_ in intervals if h <= lo]
        seeds += [(a,b) for a,b,c in triples if prev[a] == prev[c]]
        now = close(n, seeds, incident, len(implications))
        if any(now[a] == now[b] and h > hi for a,b,_,hi in intervals):
            return None
        if h == horizon+1 and any(i != v for i, v in enumerate(now)):
            return None

        child_members = [[] for _ in range(n)]
        child_ids = [[] for _ in range(n)]
        for i, child in enumerate(now):
            if not child_members[child]:
                child_ids[prev[i]].append(child)
            child_members[child].append(i)
        for group in child_ids:
            for x, y in combinations(group, 2):
                for i, j in product(child_members[x], child_members[y]):
                    matrix[i][j] = matrix[j][i] = h-1
        prev = now
    return matrix
