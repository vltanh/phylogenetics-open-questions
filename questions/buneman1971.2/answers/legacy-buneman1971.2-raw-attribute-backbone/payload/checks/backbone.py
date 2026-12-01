"""Exact consensus and split statuses from complete, weighted binary columns.

The graph algorithms also accept positive integer vertex weights directly.
"""
from collections import deque
from itertools import combinations


def raw_splits(columns, n):
    """Return oriented nontrivial splits and support shared by every tree."""
    if n < 3:
        raise ValueError("at least three labeled taxa are required")
    full = (1 << n)-1
    weights = {}
    fixed = 0
    for column,w in columns:
        if len(column) != n or any(b not in (0,1) for b in column):
            raise ValueError("columns must be complete and binary")
        if not isinstance(w,int) or w <= 0:
            raise ValueError("weights must be positive integers")
        side = sum(1 << i for i,b in enumerate(column) if b)
        if side & 1:
            side ^= full
        size = side.bit_count()
        if size < 2 or size > n-2:
            fixed += w
        else:
            weights[side] = weights.get(side,0)+w
    return weights,fixed


def compatible(x,y):
    common = x & y
    return common == 0 or common == x or common == y


def conflict_graph(keys):
    adj = {v:set() for v in keys}
    for u,v in combinations(keys,2):
        if not compatible(u,v):
            adj[u].add(v)
            adj[v].add(u)
    return adj


def coloring(nodes, adj):
    """Return a two-coloring or an endpoint of a monochromatic conflict."""
    color = {}
    for root in nodes:
        if root in color:
            continue
        color[root] = 0
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v not in nodes:
                    continue
                if v not in color:
                    color[v] = 1-color[u]
                    queue.append(v)
                elif color[v] == color[u]:
                    return None,v
    return color,None


def choose_modulator(nodes,adj):
    """Construct a deletion set. Its size need not be minimum."""
    remaining = set(nodes)
    while True:
        color,conflict = coloring(remaining,adj)
        if color is not None:
            return set(nodes)-remaining
        remaining.remove(conflict)


def reachable(graph, start):
    seen = {start}
    queue = deque([start])
    while queue:
        for v in graph[queue.popleft()]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    return seen


def bipartite_opt(weights, adj, color, nodes):
    """Value, intersection, union and one witness of maximum independent sets."""
    source,sink = object(),object()
    residual = {v:{} for v in nodes}
    residual[source] = {}
    residual[sink] = {}
    def arc(u,v,capacity):
        residual[u][v] = capacity
        residual[v][u] = 0
    total = sum(weights[v] for v in nodes)
    for v in nodes:
        if color[v] == 0:
            arc(source,v,weights[v])
            for u in adj[v] & nodes:
                arc(v,u,total+1)
        else:
            arc(v,sink,weights[v])
    flow = 0
    while True:
        pred = {source:None}
        queue = deque([source])
        while queue and sink not in pred:
            u = queue.popleft()
            for v,capacity in residual[u].items():
                if capacity and v not in pred:
                    pred[v] = u
                    queue.append(v)
        if sink not in pred:
            break
        v = sink
        delta = total+1
        while v is not source:
            u = pred[v]
            delta = min(delta,residual[u][v])
            v = u
        v = sink
        while v is not source:
            u = pred[v]
            residual[u][v] -= delta
            residual[v][u] += delta
            v = u
        flow += delta
    positive = {v:{u for u,c in row.items() if c} for v,row in residual.items()}
    reverse = {v:set() for v in positive}
    for v,neigh in positive.items():
        for u in neigh:
            reverse[u].add(v)
    a = reachable(positive,source)
    b = reachable(reverse,sink)
    left = {v for v in nodes if color[v] == 0}
    right = nodes-left
    forced = (left & a) | (right & b)
    impossible = (left & b) | (right & a)
    witness = (left & a) | (right-a)
    return total-flow,forced,nodes-impossible,witness


def optimal_family(weights, adj, modulator=None):
    nodes = set(weights)
    if modulator is None:
        modulator = choose_modulator(nodes,adj)
    fixed = sorted(set(modulator))
    if not set(fixed) <= nodes:
        raise ValueError("unknown modulator vertex")
    core = nodes-set(fixed)
    color,conflict = coloring(core,adj)
    if conflict is not None:
        raise ValueError("deleting the supplied vertices must leave a bipartite graph")
    best = -1
    flows = 0
    for size in range(len(fixed)+1):
        for branch in combinations(fixed,size):
            included = set(branch)
            if any(adj[v] & included for v in included):
                continue
            allowed = core-set().union(*(adj[v] for v in included))
            value,each,some,single = bipartite_opt(weights,adj,color,allowed)
            flows += 1
            value += sum(weights[v] for v in branch)
            if value > best:
                best = value
                forced = each | included
                possible = some | included
                witness = single | included
            elif value == best:
                forced &= each | included
                possible |= some | included
    return dict(value=best,forced=forced,optional=possible-forced,
                absent=nodes-possible,witness=witness,flows=flows,modulator=set(fixed))


def hierarchy(n, sides):
    """Orient at taxon zero and return the least-resolved nested tree."""
    full = (1 << n)-1
    clades = set(sides) | {1 << i for i in range(n)} | {full}
    children = {x:[] for x in clades}
    for x in clades-{full}:
        parent = min((y for y in clades if y != x and x & y == x),key=int.bit_count)
        children[parent].append(x)
    built = {}
    for x in sorted(clades,key=int.bit_count):
        built[x] = (x.bit_length()-1 if not children[x] else
                    tuple(built[y] for y in sorted(children[x])))
    return built[full]


def reconstruct(columns, n, modulator=None):
    weights,fixed = raw_splits(columns,n)
    solution = optimal_family(weights,conflict_graph(weights),modulator)
    solution['value'] += fixed
    solution['consensus_tree'] = hierarchy(n,solution['forced'])
    solution['example_tree'] = hierarchy(n,solution['witness'])
    return solution


def realize_graph(weights, adj):
    """Build a complete character matrix whose binary split conflicts equal adj."""
    vertices = list(weights)
    index = {v:i for i,v in enumerate(vertices)}
    edges = [(u,v) for u in vertices for v in adj[u] if index[u] < index[v]]
    n = 2+2*len(vertices)+len(edges)
    data = {v:[0]*n for v in vertices}
    for v,i in index.items():
        data[v][2+2*i:4+2*i] = [1,1]
    for i,(u,v) in enumerate(edges, 2+2*len(vertices)):
        data[u][i] = data[v][i] = 1
    return n,[(data[v],weights[v]) for v in vertices]


def split_scores(columns,n,h):
    """Best scores with and without a possibly unobserved nontrivial split."""
    full = (1 << n)-1
    if not 0 <= h <= full or not 2 <= h.bit_count() <= n-2:
        raise ValueError("query must be a nontrivial split on the given taxa")
    if h & 1:
        h ^= full
    weights,base = raw_splits(columns,n)
    def best(accept):
        sub = {v:w for v,w in weights.items() if accept(v)}
        return base+optimal_family(sub,conflict_graph(sub))['value']
    return best(lambda v:compatible(h,v)),best(lambda v:v != h)
