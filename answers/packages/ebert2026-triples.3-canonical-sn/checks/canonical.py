"""Read the canonical LCA-DAG's required-triple survivors using leaf closures."""
from collections import deque, defaultdict


def pair(a, b):
    return frozenset((a, b))


def clauses(triples):
    return [(pair(x, z), y) for x, y, z in triples] + [(pair(y, z), x) for x, y, z in triples]


def make_closer(rules):
    dependents = defaultdict(list)
    for premise, head in rules:
        a, b = premise
        dependents[a].append((b, head))
        dependents[b].append((a, head))

    def close(s):
        reached = set(s)
        queue = deque(s)
        while queue:
            a = queue.popleft()
            for b, v in dependents[a]:
                if b in reached and v not in reached:
                    reached.add(v)
                    queue.append(v)
        return frozenset(reached)
    return close


def required_survivors(n, required, forbidden=()):
    """Input triples have the form (x,y,z) encoding xy|z on distinct leaves."""
    required = tuple(required)
    forbidden = tuple(forbidden)
    rules = clauses(required)
    if not forbidden:
        close = make_closer(rules)
        cherries = {pair(x, y) for x, y, _ in required}
        clusters = {cherry: close(cherry) for cherry in cherries}
        return {(x, y, z) for x, y, z in required if z not in clusters[pair(x, y)]}

    support = {pair(i,i) for i in range(n)}
    for x, y, z in required:
        support.update((pair(x,y),pair(x,z),pair(y,z)))
    while True:
        close = make_closer(rules)
        clusters = {p:close(p) for p in support}
        updates = set()
        for x, y, z in forbidden:
            a, b, c = pair(x,y),pair(x,z),pair(y,z)
            if a in support and b in support and c in support:
                if y in clusters[b] and x in clusters[c] and z not in clusters[a]:
                    updates.add((a,z))
        if not updates:
            return {(x,y,z) for x,y,z in required if z not in clusters[pair(x,y)]}
        rules.extend(updates)


def cyclic_family(n):
    """Dense thin example with no surviving required triple, for n >= 4."""
    from itertools import combinations
    if n < 4:
        raise ValueError("Expected at least four taxa")
    selected = {}
    for i in range(n):
        j,k = (i+1)%n, (i+2)%n
        selected[frozenset((i,j,k))] = (*sorted((i,j)),k)
    for triple in combinations(range(n),3):
        group = frozenset(triple)
        if group in selected:
            continue
        allowed = [edge for edge in combinations(triple,2) if edge != (0,2)]
        adjacent = [edge for edge in allowed if edge[1]-edge[0] in (1,n-1)]
        x,y = (adjacent or allowed)[0]
        z, = group - {x,y}
        selected[group]=(x,y,z)
    return list(selected.values())
