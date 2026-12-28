"""Worklist least closure and three LCA-constraint realization conventions.

Represent leaf pairs as sorted length-two tuples, using (x, x) for a singleton.
A constraint (p, q) has p's LCA below or equal to q's LCA.
"""
from collections import defaultdict, deque


def support(relation):
    return {pair for edge in relation for pair in edge}


def closure(labels, required, forbidden):
    """Return the support-indexed adjacency matrix and lists of settled facts."""
    items = sorted(support(required) | {(a,a) for a in labels})
    index = {pair:i for i,pair in enumerate(items)}
    m = len(items)
    fact = [bytearray(m) for _ in items]
    outgoing, incoming = [[] for _ in items], [[] for _ in items]
    blocked = [bytearray(m) for _ in items]
    incident = [[] for _ in items]
    events = deque()

    def add(i,j):
        if not fact[i][j]:
            fact[i][j] = 1
            outgoing[i].append(j)
            incoming[j].append(i)
            events.append((i,j))

    for p,q in forbidden:
        if p in index and q in index:
            blocked[index[p]][index[q]] = 1

    for i,(a,b) in enumerate(items):
        add(i,i)
        if a!=b:
            ai,bi = index[a,a],index[b,b]
            add(ai,i)
            add(bi,i)
            incident[ai].append((i,bi))
            incident[bi].append((i,ai))
    for p,q in required:
        add(index[p],index[q])

    while events:
        p,q = events.popleft()
        for i in incoming[p]:
            add(i,q)
        for j in outgoing[q]:
            add(p,j)
        for pair,other in incident[p]:
            if fact[other][q]:
                add(pair,q)
        if blocked[p][q]:
            add(q,p)
    return items,index,fact,outgoing,incoming


def scc(n, edges):
    forward, backward = [[] for _ in range(n)], [[] for _ in range(n)]
    for i,j in edges:
        forward[i].append(j)
        backward[j].append(i)
    visited, order = set(), []
    for start in range(n):
        if start not in visited:
            visited.add(start)
            agenda = [(start,iter(forward[start]))]
            while agenda:
                x, children = agenda[-1]
                y = next(children,None)
                if y is None:
                    agenda.pop()
                    order.append(x)
                elif y not in visited:
                    visited.add(y)
                    agenda.append((y,iter(forward[y])))
    component = [-1]*n
    for start in reversed(order):
        if component[start] == -1:
            component[start] = start
            agenda = [start]
            for u in agenda:
                for v in backward[u]:
                    if component[v] == -1:
                        component[v] = start
                        agenda.append(v)
    return component


def realize(labels, required, forbidden, variant='strict-forbidden',
            strict_required=False, hasse=False, network=False):
    """A directed acyclic witness, or None when no witness exists."""
    labels = tuple(labels)
    if variant not in ('strict-forbidden', 'weak-forbidden', 'defined-forbidden'):
        raise ValueError('Unknown forbidden-constraint convention')
    required,forbidden = set(required),set(forbidden)
    seed = required
    if variant == 'defined-forbidden':
        seed = required | {(p,p) for p in support(forbidden)}
    loop_rules = set() if variant == 'weak-forbidden' else forbidden
    items,index,fact,outgoing,incoming = closure(labels,seed,loop_rules)
    scc_r = scc(len(items), [(index[p],index[q]) for p,q in required])

    if any(len(incoming[index[x,x]])>1 for x in labels):
        return None
    for p,q in required:
        i,j = index[p],index[q]
        same_component = scc_r[i]==scc_r[j]
        if (strict_required and same_component) or (not same_component and fact[j][i]):
            return None
    if variant == 'weak-forbidden':
        for p,q in forbidden:
            if p in index and q in index and fact[index[p]][index[q]]:
                return None

    classes = [-1] * len(items)
    num_classes = 0
    for p in range(len(items)):
        if classes[p] == -1:
            for q in outgoing[p]:
                if fact[q][p]:
                    classes[q] = num_classes
            num_classes += 1

    # This is the strict quotient order, oriented from ancestors to descendants.
    child = [set() for _ in range(num_classes)]
    for p, edges in enumerate(outgoing):
        for q in edges:
            if classes[p] != classes[q]:
                child[classes[q]].add(classes[p])
    if hasse:
        ancestors = [0]*len(child)
        descendants = [0]*len(child)
        for p,neighbors in enumerate(child):
            for q in neighbors:
                ancestors[q] |= 1<<p
                descendants[p] |= 1<<q
        child = [{q for q in neighbors if not descendants[p] & ancestors[q]}
                 for p,neighbors in enumerate(child)]
    leaf_vertices = {x:classes[index[x,x]] for x in labels}
    for a,b in support(forbidden).difference(index):
        xy = {leaf_vertices[a],leaf_vertices[b]}
        child.extend((set(xy),set(xy)))
    if network:
        roots = set(range(len(child)))
        for neighbors in child:
            roots.difference_update(neighbors)
        if len(roots)>1:
            child.append(roots)
    return child,leaf_vertices


def circuit_instance(gates):
    """Height-two RF encoding of one constant/AND/OR gate output."""
    n = len(gates)
    d,s,t = n,n+1,n+2
    yes = (s,t)
    r = {((d,d),yes)}
    for i,gate in enumerate(gates):
        r.add(((d,d),(i,d)))
        if gate[0] == 'True':
            r.add(((i,i),yes))
        elif gate[0] == 'OR':
            for j in gate[1:]:
                r.add(((i,i),(j,d)))
        elif gate[0] == 'AND':
            a,b = gate[1:]
            target = (a,d) if a==b else tuple(sorted((a,b)))
            r.add(((i,i),target))
    return tuple(range(n+3)),r,((n-1,n-1),yes)
