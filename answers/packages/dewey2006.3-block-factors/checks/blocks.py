"""Ordered projection, block decomposition, and exact trace amalgamation."""

from heapq import heapify, heappop, heappush


def edge_blocks(row_count, edges):
    """Return the edge sets of the biconnected blocks, with bridges as blocks."""
    neighbors = [[] for _ in range(row_count)]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    stamp = {}
    low = {}
    parent = {}
    stack = []
    blocks = []
    for root in range(row_count):
        if root in stamp:
            continue
        stamp[root] = low[root] = len(stamp)
        frames = [(root, iter(neighbors[root]))]
        while frames:
            u, adjacent = frames[-1]
            v = next(adjacent, None)
            if v is None:
                frames.pop()
                if u in parent:
                    v = parent[u]
                    low[v] = min(low[v], low[u])
                    if low[u] >= stamp[v]:
                        end = tuple(sorted((u, v)))
                        block = []
                        while not block or block[-1] != end:
                            block.append(stack.pop())
                        blocks.append(tuple(sorted(block)))
                continue
            edge = tuple(sorted((u, v)))
            if v not in stamp:
                stack.append(edge)
                parent[v] = u
                stamp[v] = low[v] = len(stamp)
                frames.append((v, iter(neighbors[v])))
            elif v != parent.get(u) and stamp[v] < stamp[u]:
                stack.append(edge)
                low[u] = min(low[u], stamp[v])
    return sorted(blocks)


def project(columns, rows):
    return tuple(view for col in columns if (view := tuple(item for item in col if item[0] in rows)))


def glue(alignments):
    """Identify copies of each residue, then topologically order the resulting columns."""
    starts = []
    columns = []
    for aln in alignments:
        starts.append((len(columns), len(columns) + len(aln)))
        columns.extend(aln)

    parent = list(range(len(columns)))
    size = [1] * len(columns)

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    first = {}
    for idx, col in enumerate(columns):
        for item in col:
            earlier = first.setdefault(item, idx)
            a, b = root(idx), root(earlier)
            if a != b:
                if size[a] < size[b]:
                    a, b = b, a
                parent[b] = a
                size[a] += size[b]

    representatives = [root(i) for i in range(len(columns))]
    members = {}
    for col, representative in zip(columns, representatives):
        group = members.setdefault(representative, {})
        for row, pos in col:
            if group.setdefault(row, pos) != pos:
                raise ValueError("a proposed column has distinct residues from the same row")

    successors = {i: set() for i in members}
    indegree = dict.fromkeys(members, 0)
    for lo, hi in starts:
        for i in range(lo + 1, hi):
            u, v = representatives[i - 1], representatives[i]
            if v not in successors[u]:
                successors[u].add(v)
                indegree[v] += 1

    ready = [i for i in members if indegree[i] == 0]
    heapify(ready)
    alignment = []
    while ready:
        u = heappop(ready)
        alignment.append(tuple(sorted(members[u].items())))
        for v in successors[u]:
            indegree[v] -= 1
            if indegree[v] == 0:
                heappush(ready, v)
    if len(alignment) != len(members):
        raise ValueError("the projected column orders contain a cycle")
    return tuple(alignment)
