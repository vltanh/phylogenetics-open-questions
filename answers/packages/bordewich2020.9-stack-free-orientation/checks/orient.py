"""Minimum-stack orientations of unrooted binary graphs (integer vertex labels)."""
from itertools import combinations, permutations, product


def adjacency(edges):
    adj = {}
    for u,v in edges:
        if u == v or v in adj.get(u, ()):
            raise ValueError("expected a simple graph")
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    return adj


def elimination_bags(adj):
    """A deterministic heuristic; the DP is exact for every tree decomposition."""
    fill = {v: set(ns) for v,ns in adj.items()}
    order, bags = [], []
    while fill:
        u = min(fill, key=lambda v: (len(fill[v]), v))
        ns = fill.pop(u)
        order.append(u)
        bags.append(frozenset({u} | ns))
        for v in ns:
            fill[v].remove(u)
            fill[v].update(ns - {v})
    parents = []
    for i, bag in enumerate(bags):
        sep = bag - {order[i]}
        parents.append(next((j for j in range(i+1,len(bags)) if sep <= bags[j]), None))
    return bags, parents


def check_decomposition(adj, bags, parents):
    """Verify child-first parent indices, edge coverage and connected occurrences."""
    if not bags or len(parents) != len(bags) or parents[-1] is not None:
        raise ValueError("decomposition must have one last root bag")
    if any(p is None or not i < p < len(bags) for i,p in enumerate(parents[:-1])):
        raise ValueError("list each child before its parent")
    if set().union(*bags) != set(adj):
        raise ValueError("bags must cover exactly the graph vertices")
    for u, neighbours in adj.items():
        indices = [i for i,b in enumerate(bags) if u in b]
        connected_edges = sum(parents[i] is not None and u in bags[parents[i]] for i in indices)
        if connected_edges != len(indices)-1:
            raise ValueError("disconnected bag occurrences")
        if any(not any(v in bags[i] for i in indices) for v in neighbours):
            raise ValueError("uncovered graph edge")


def fixed_root(adj, root, decomposition=None):
    """Solve the already subdivided graph. Optional bags are in child-first order."""
    bags, parents = elimination_bags(adj) if decomposition is None else decomposition
    children = [[] for _ in bags]
    for i,p in enumerate(parents[:-1]):
        children[p].append(i)
    assigned = [[] for _ in bags]
    for u in adj:
        for v in adj[u]:
            if u < v:
                i = next(j for j,b in enumerate(bags) if u in b and v in b)
                assigned[i].append((u,v))
    tables = []
    for i,bag in enumerate(bags):
        table = {}
        parent_sep = bag & bags[parents[i]] if parents[i] is not None else frozenset()
        seps = [bag & bags[j] for j in children[i]]
        for order in permutations(sorted(bag)):
            earlier = set()
            domains = []
            for u in order:
                needed = adj[u] & earlier
                outside = sorted(adj[u] - bag)
                targets = (0,) if u == root else (1,) if len(adj[u]) == 1 else (1,2)
                domains.append([frozenset(needed | set(extra)) for d in targets
                                if 0 <= d - len(needed) <= len(outside)
                                for extra in combinations(outside, d-len(needed))])
                earlier.add(u)
            for chosen in product(*domains):
                state = tuple(zip(order, chosen))
                costs = sum(len(chosen[order.index(u)]) == len(chosen[order.index(v)]) == 2
                            for u,v in assigned[i])
                keys = [tuple(s for s in state if s[0] in sep) for sep in seps]
                if any(key not in tables[j] for j,key in zip(children[i],keys)):
                    continue
                costs += sum(tables[j][key][0] for j,key in zip(children[i],keys))
                key = tuple(s for s in state if s[0] in parent_sep)
                if key not in table or costs < table[key][0]:
                    table[key] = (costs,state,keys)
        tables.append(table)
    if () not in tables[-1]:
        return None
    stack = [(len(bags)-1, ())]
    arcs = set()
    while stack:
        i, key = stack.pop()
        _, state, keys = tables[i][key]
        arcs.update((p,v) for v,ps in state for p in ps)
        stack.extend(zip(children[i], keys))
    return tables[-1][()][0], frozenset(arcs)


def minimum_stacks(edges, decomposition=None):
    """Return (minimum, root edge, arc set) or None. New root is max(vertices)+1."""
    edges = tuple(tuple(sorted(e)) for e in edges)
    adj = adjacency(edges)
    if not adj or not all(len(ns) in (1,3) for ns in adj.values()):
        raise ValueError("each vertex must have degree one or three")
    seen, stack = set(), [next(iter(adj))]
    while stack:
        v = stack.pop()
        if v not in seen:
            seen.add(v)
            stack.extend(adj[v]-seen)
    if len(seen) != len(adj):
        raise ValueError("expected a connected graph")
    if not any(len(ns) == 1 for ns in adj.values()):
        raise ValueError("expected at least one leaf")
    bags, parents = elimination_bags(adj) if decomposition is None else decomposition
    check_decomposition(adj,bags,parents)
    root = max(adj) + 1
    best = None
    for u,v in edges:
        split = {w: set(ns) for w, ns in adj.items()}
        split[u].remove(v)
        split[v].remove(u)
        split[u].add(root)
        split[v].add(root)
        split[root] = {u,v}
        edge_bag = next(i for i,b in enumerate(bags) if u in b and v in b)
        extended = ([frozenset({u,v,root}),*bags],
                    [edge_bag+1,*[None if p is None else p+1 for p in parents]])
        result = fixed_root(split, root, extended)
        if result is not None and (best is None or result[0] < best[0]):
            best = (result[0], (u,v), result[1])
            if best[0] == 0:
                break
    return best


def sat_network(clauses, assignment=None, *, allow_stacks=False):
    """Build the bridge construction and, given satisfying bits, a rooted witness.

    Set allow_stacks to accept a nonsatisfying assignment and return an
    ordinary binary orientation. Each failed clause creates one stack per copy.
    Variables are positive integers. Negative literals are represented by negation
    of the variable number. Repeated occurrences have distinct ports.
    """
    if not clauses or any(len(c) != 3 or any(type(x) is not int or not x for x in c)
                          for c in clauses):
        raise ValueError("expected a nonempty list of triples of nonzero integers")
    values = {} if assignment is None else assignment
    literals = [x for row in clauses for x in row]
    bits = [bool(values.get(abs(x), False)) != (x < 0) for x in literals]
    groups = {}
    for i, x in enumerate(literals):
        groups.setdefault(abs(x), []).append(i)
    edges = []
    roots = []
    labels = {}

    def v(*index):
        return labels.setdefault((side, *index), len(labels))

    for side in (0, 1):
        previous = None
        for i, x in enumerate(literals):
            a, b, c, d = [v('ring', i, j) for j in range(4)]
            for j, target in enumerate((a, b)):
                start, feed, stop = [v('supply', i, j, t) for t in range(3)]
                if previous is None:
                    roots.append(start)
                else:
                    edges.append((previous, start))
                edges.extend(((start, feed), (start, stop), (feed, stop), (feed, target)))
                previous = stop
            port, other = (c, d) if x > 0 else (d, c)
            edges.extend(((port, v('clause', i//3, i%3)), (other, v('dummy', i))))
            edges.append((b, c))
            if values.get(abs(x), False):
                edges.extend(((a, b), (c, d)))
            else:
                edges.extend(((b, a), (d, c)))
        edges.append((previous, v('end')))
        for group in groups.values():
            for i, j in zip(group, group[1:] + group[:1]):
                edges.append((v('ring', j, 0), v('ring', i, 3)))
        for j in range(len(clauses)):
            a, b, c, u, z = [v('clause', j, k) for k in range(5)]
            # u separates a and z. The other two ports meet z directly.
            if bits[3*j]:
                edges.extend(((z, u), (u, a), (b, z), (c, z)))
            elif bits[3*j+1]:
                edges.extend(((a, u), (z, u), (z, b), (c, z)))
            elif bits[3*j+2]:
                edges.extend(((a, u), (z, u), (b, z), (z, c)))
            elif assignment is not None and not allow_stacks:
                raise ValueError("the assignment must satisfy every clause")
            else:
                edges.extend(((a, u), (z, u), (b, z), (z, c)))
            edges.extend((y, v('leaf', j, k)) for k, y in enumerate((a, b, c, u)))
    root = len(labels)
    witness = frozenset(edges + [(root, x) for x in roots]) if assignment is not None else None
    return [tuple(sorted(e)) for e in edges + [tuple(roots)]], tuple(roots), witness
