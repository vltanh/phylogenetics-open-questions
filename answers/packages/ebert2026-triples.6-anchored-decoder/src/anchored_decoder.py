"""Reconstruct binary shortcut-free level-1 networks from anchored triples.

Leaves are comparable labels. The network is represented as nested tuples:
('L', label), ('T', child1, child2), or ('G', first_side, second_side, hybrid_child).
A gall side is a tuple of pendant components ordered away from its split.
"""
from collections import defaultdict, deque
from itertools import combinations


def ordered_children(a, b):
    return (a, b) if a < b else (b, a)


def fork(a, b):
    return ('T', *ordered_children(a, b))


def gall(a, b, h):
    return ('G', *ordered_children(tuple(a), tuple(b)), h)


def arcs_of(tree):
    out, leaves = [], {}

    def allocate():
        vertex = len(out)
        out.append([])
        return vertex

    def build(net):
        apex = allocate()
        if net[0] == 'L':
            leaves[apex] = net[1]
        elif net[0] == 'T':
            out[apex] = [build(net[1]), build(net[2])]
        else:
            hybrid = allocate()
            out[hybrid].append(build(net[3]))
            for side in net[1:3]:
                parent = apex
                for block in side:
                    attach = allocate()
                    out[parent].append(attach)
                    out[attach].append(build(block))
                    parent = attach
                out[parent].append(hybrid)
        return apex

    build(tree)
    return out, leaves


def from_arcs(out, leaves):
    """Direct oracle from reachability and pairwise minimal common ancestors."""
    children_first, scheduled = [], set()
    for start in range(len(out)):
        stack = [(start, False)]
        while stack:
            vertex, finish = stack.pop()
            if finish:
                children_first.append(vertex)
            elif vertex not in scheduled:
                scheduled.add(vertex)
                stack.append((vertex, True))
                stack.extend((child, False) for child in out[vertex])

    descendants = {}
    for u in children_first:
        descendants[u] = {u}.union(*(descendants[v] for v in out[u]))

    verts = sorted(leaves)
    lca = {}
    for x, y in combinations(verts, 2):
        common = {u for u, rows in descendants.items() if x in rows and y in rows}
        minimum = {u for u in common if not any(v != u and v in common for v in out[u])}
        if len(minimum) != 1:
            raise ValueError('Expected a unique pairwise lowest common ancestor')
        lca[x,y] = lca[y,x] = minimum.pop()

    triples = set()
    for x in verts:
        for y,z in combinations((v for v in verts if v != x), 2):
            a,b = lca[x,y],lca[x,z]
            if a == b:
                continue
            if a in descendants[b]:
                triples.add((leaves[x],leaves[y],leaves[z]))
            elif b in descendants[a]:
                triples.add((leaves[x],leaves[z],leaves[y]))
    return triples


def decode(labels, triples):
    """Recover the shortcut-free representative or reject a nonrealizable set."""
    labels = tuple(sorted(labels))
    if not labels or len(set(labels)) != len(labels):
        raise ValueError('Expected distinct leaf labels in a nonempty set')
    triples = set(triples)
    all_labels = set(labels)
    if any(len(set(t)) != 3 or not set(t) <= all_labels for t in triples):
        raise ValueError('A triple must have three distinct known labels')

    def witness(a,b,c):
        return (a,b,c) in triples or (b,a,c) in triples

    all_counts = {(a,b):sum(witness(a,b,c) for c in labels if c not in (a,b))
                  for a,b in combinations(labels,2)}

    def recover(block, counts):
        if len(block) == 1:
            return ('L',block[0])
        adj = {a:set() for a in block}
        for (a,b), degree in counts.items():
            if degree == 0:
                adj[a].add(b)
                adj[b].add(a)

        active = {a for a in block if adj[a]}
        hybrid = tuple(a for a in block if a not in active)
        if not active:
            raise ValueError('No pair with an LCA at the root')
        color = {min(active):0}
        agenda = deque(color)
        while agenda:
            a = agenda.popleft()
            for b in adj[a]:
                if b not in color:
                    color[b] = 1-color[a]
                    agenda.append(b)
                elif color[a] == color[b]:
                    raise ValueError('Pairs without witnesses must form a bipartite graph')
        left = tuple(a for a in block if color.get(a) == 0)
        right = tuple(a for a in block if color.get(a) == 1)
        if set(color) != active or any(len(adj[a]) != len(right) for a in left):
            raise ValueError('Expected one complete bipartite component')

        def subtree(part):
            outside = set(block).difference(part)
            updated = {(a,b):counts[a,b]-sum(witness(a,b,c) for c in outside)
                       for a,b in combinations(part,2)}
            return recover(part, updated)

        if not hybrid:
            return fork(subtree(left), subtree(right))

        anchor = hybrid[0]

        def side(parts):
            blocks = defaultdict(list)
            for a in parts:
                # The deeper attachments have smaller rank.
                rank = sum((anchor,b,a) in triples for b in parts if b != a)
                blocks[rank].append(a)
            return tuple(subtree(tuple(blocks[k])) for k in sorted(blocks,reverse=True))

        return gall(side(left), side(right), subtree(hybrid))

    result = recover(labels, all_counts)
    if from_arcs(*arcs_of(result)) != triples:
        raise ValueError('No shortcut-free binary level-1 network realizes the input')
    return result
