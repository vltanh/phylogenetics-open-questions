"""Terminal-planar inference for weighted positive rooted triplets and complete trees."""
from collections import defaultdict
from itertools import combinations

def best_order(n, observations):
    """Return optimal displayed weight and order. Use nonnegative integer/rational weights."""
    if n < 1:
        raise ValueError("need at least one taxon")
    by_out = [[] for _ in range(n)]
    total = 0
    for a, b, c, weight in observations:
        if len({a,b,c}) != 3 or not all(0 <= x < n for x in (a,b,c)) or weight < 0:
            raise ValueError("invalid triplet or weight")
        by_out[c].append((1<<a, 1<<b, weight))
        total += weight
    cost = [0] * (1<<n)
    last = [-1] * (1<<n)
    for subset in range(1, 1<<n):
        todo, optimum = subset, None
        while todo:
            bit = todo & -todo
            todo ^= bit
            c = bit.bit_length()-1
            earlier = subset ^ bit
            penalty = sum(w for a,b,w in by_out[c] if bool(a & earlier) != bool(b & earlier))
            value = cost[earlier] + penalty
            if optimum is None or value < optimum:
                optimum, last[subset] = value, c
        cost[subset] = optimum
    subset, seq = (1<<n)-1, []
    while subset:
        seq.append(last[subset])
        subset ^= 1<<seq[-1]
    return total-cost[-1], seq[::-1]

def interval_network(order):
    """Return straight-line integer coordinates, binary arcs and taxon-to-leaf map."""
    n = len(order)
    if n == 0 or len(set(order)) != n:
        raise ValueError("expected a nonempty order of distinct leaves")
    arcs, pos, leaves, top, bottom = [], {}, {}, {}, {}
    for size in range(1,n+1):
        for i in range(n-size+1):
            j = i+size-1
            key = i,j
            x, y = 4*(i+j), 4*(j-i)
            top[key] = bottom[key] = (i,j,0)
            pos[top[key]] = x,y
            if i > 0 and j < n-1:
                bottom[key] = (i,j,1)
                pos[top[key]] = x,y+1
                pos[bottom[key]] = x,y-1
                arcs.append((top[key], bottom[key]))
            if size == 1:
                leaves[order[i]] = bottom[key]
            else:
                for child in ((i+1,j),(i,j-1)):
                    arcs.append((bottom[key],top[child]))
    return pos, arcs, leaves

def tree_route(tree, order):
    """Certify a full tree by a directed subdivision; return the used arcs."""
    idx = {x:i for i,x in enumerate(order)}
    _, arcs, _ = interval_network(order)
    arcset = set(arcs)
    used = set()
    def visit(t):
        if not isinstance(t,tuple):
            i = idx[t]
            if ((i,i,0),(i,i,1)) in arcset:
                used.add(((i,i,0),(i,i,1)))
            return i,i
        a,b = sorted((visit(t[0]),visit(t[1])))
        if a[1]+1 != b[0]:
            raise ValueError("the tree has a noninterval cluster")
        lo,k,end = a[0],a[1],b[1]
        def carry(points):
            previous = None
            for i,j in points:
                u,v = (i,j,0),(i,j,1)
                if previous is not None:
                    used.add((previous,u))
                if (u,v) in arcset:
                    used.add((u,v))
                    previous = v
                else:
                    previous = u
        carry((lo,j) for j in range(end,k-1,-1))
        carry((i,end) for i in range(lo,k+2))
        return lo,end
    if visit(tree) != (0,len(order)-1) or not used <= arcset:
        raise ValueError("tree must use exactly the ordered taxa")
    return used

def interval_graph(family):
    """Recognize the intersection graph of the supplied rows as chordal and AT-free."""
    rows = list(set(family))
    n = len(rows)
    adj = [{j for j in range(n) if i != j and row & rows[j]} for i,row in enumerate(rows)]
    vertices = set(range(n))
    remaining, weight, picked = vertices.copy(), [0]*n, []
    while remaining:
        v = max(remaining,key=weight.__getitem__)
        remaining.remove(v)
        picked.append(v)
        for u in adj[v] & remaining:
            weight[u] += 1
    earlier = set()
    for x in picked:
        neighbors = adj[x] & earlier
        if any(neighbors - {v} - adj[v] for v in neighbors):
            return False
        earlier.add(x)
    components = []
    for v in vertices:
        left = vertices - adj[v] - {v}
        seen = {}
        while left:
            root = left.pop()
            seen[root] = root
            stack = [root]
            while stack:
                group = adj[stack.pop()] & left
                left -= group
                stack.extend(group)
                seen.update(dict.fromkeys(group,root))
        components.append(seen)
    for a,b,c in combinations(range(n),3):
        if a in adj[b] or a in adj[c] or b in adj[c]:
            continue
        if all(components[z][x] == components[z][y]
               for x,y,z in ((a,b,c),(a,c,b),(b,c,a))):
            return False
    return True

def full_tree_order(n, clusters):
    """Polynomial constructive consecutive-ones test. Rows are clades on all n taxa."""
    X = frozenset(range(n))
    given = {frozenset(c) for c in clusters}
    if n < 1 or any(not c or not c <= X for c in given):
        raise ValueError("invalid clade")
    anchor = frozenset([n])
    rows = given | {X,anchor} | {frozenset([x]) for x in X}
    if not interval_graph(rows):
        return None
    order, prefix = [], anchor
    while len(order) < n:
        for x in sorted(X-prefix):
            next_prefix = prefix|{x}
            if interval_graph(rows|{next_prefix}):
                rows.add(next_prefix)
                order.append(x)
                prefix = next_prefix
                break
        else:
            raise AssertionError("interval order lost")
    return order
