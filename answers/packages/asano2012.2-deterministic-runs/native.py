"""Native cluster intervals from spanning-tree subtrees and block-local reachability."""


def validate(children, leaves):
    if not children or set(leaves) != {v for v, row in enumerate(children) if not row}:
        raise ValueError("Label each sink of a nonempty network")
    if len(set(leaves.values())) != len(leaves):
        raise ValueError("Leaf labels must be distinct within each network")
    for v, row in enumerate(children):
        if any(w <= v or w >= len(children) for w in row) or len(row) != len(set(row)):
            raise ValueError("Supply a simple DAG in topological order")


def blocks(edges, incident):
    """Return edge blocks and the undirected DFS parent edge of each vertex."""
    discovery = [-1] * len(incident)
    low = discovery.copy()
    parent = [None] * len(incident)
    stack = [(0, iter(incident[0]))]
    discovery[0] = low[0] = 0
    clock = 1
    active = []
    result = []

    def opposite(edge, vertex):
        a, b = edges[edge]
        return a if b == vertex else b

    while stack:
        v, pending = stack[-1]
        edge = next(pending, None)
        if edge is None:
            stack.pop()
            entering = parent[v]
            if entering is None:
                continue
            p = opposite(entering, v)
            low[p] = min(low[p], low[v])
            if low[v] >= discovery[p]:
                block = []
                while active[-1] != entering:
                    block.append(active.pop())
                block.append(active.pop())
                result.append(block)
            continue
        if edge == parent[v]:
            continue
        w = opposite(edge, v)
        if discovery[w] == -1:
            active.append(edge)
            parent[w] = edge
            discovery[w] = low[w] = clock
            clock += 1
            stack.append((w, iter(incident[w])))
        elif discovery[w] < discovery[v]:
            active.append(edge)
            low[v] = min(low[v], discovery[w])
    return result, parent


def tree_intervals(tree, leaves):
    starts = [0] * len(tree)
    ends = [0] * len(tree)
    order = []
    stack = [(0, False)]
    while stack:
        v, leaving = stack.pop()
        if leaving:
            ends[v] = len(order)
        else:
            starts[v] = len(order)
            if v in leaves:
                order.append(leaves[v])
            stack.append((v, True))
            stack.extend((w, False) for w in reversed(tree[v]))
    return order, list(zip(starts, ends))


def native_intervals(children, leaves):
    """Emit one interval row per vertex, in a native leaf order."""
    validate(children, leaves)
    size = len(children)
    edges = []
    outgoing = [[] for _ in children]
    incident = [[] for _ in children]
    tree = [[] for _ in children]
    tree_parent = [None] * size
    for v, row in enumerate(children):
        for w in row:
            edge = len(edges)
            edges.append((v, w))
            outgoing[v].append(edge)
            incident[v].append(edge)
            incident[w].append(edge)
            if tree_parent[w] is None:
                tree_parent[w] = edge
                tree[v].append(w)
    if any(edge is None for edge in tree_parent[1:]):
        raise ValueError("Every vertex must be reachable from root 0")

    order, intervals = tree_intervals(tree, leaves)
    edge_blocks, dfs_parent = blocks(edges, incident)
    block_of = [None] * len(edges)
    vertex_block = [None] * size
    vertex_slot = [None] * size
    head_block = [None] * size
    endpoint_slots = [None] * len(edges)
    masks = []
    reticulation_heads = []

    def incidence(vertex, block):
        if vertex_block[vertex] != block:
            vertex_block[vertex] = block
            vertex_slot[vertex] = len(masks)
            masks.append(0)
        return vertex_slot[vertex]

    for block, members in enumerate(edge_blocks):
        heads = []
        for edge in members:
            v, w = edges[edge]
            tail_slot = incidence(v, block)
            head_slot = incidence(w, block)
            block_of[edge] = block
            endpoint_slots[edge] = tail_slot, head_slot
            if tree_parent[w] != edge and head_block[w] != block:
                masks[head_slot] = 1 << len(heads)
                heads.append(w)
                head_block[w] = block
        reticulation_heads.append(heads)

    # An incidence represents reachability restricted to one edge block.
    for outgoing_edges in reversed(outgoing):
        for edge in outgoing_edges:
            tail_slot, head_slot = endpoint_slots[edge]
            masks[tail_slot] |= masks[head_slot]

    def row(v):
        if v == 0:
            return [intervals[v]]
        edge = dfs_parent[v]
        tail_slot, head_slot = endpoint_slots[edge]
        slot = tail_slot if edges[edge][0] == v else head_slot
        pieces = [intervals[v]]
        for bit, head in enumerate(reticulation_heads[block_of[edge]]):
            if masks[slot] >> bit & 1:
                pieces.append(intervals[head])
        return sorted((lo, hi) for lo, hi in pieces if lo < hi)

    return order, [row(v) for v in range(size)]
