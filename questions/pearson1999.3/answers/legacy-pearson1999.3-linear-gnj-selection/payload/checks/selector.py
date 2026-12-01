"""Select one GNJ layer. Parents are tuples of unresolved central components.

A component is a taxon 0,...,n-1 or a pair of components. Score receives
(parent index, first component index, second component index), and must return
a repeatable, totally ordered *cross-parent* GNJ cost.
"""
from collections import deque
from itertools import combinations


def kth(items, k):
    """BFPRT, zero-based rank. All comparison keys are distinct."""
    if len(items) <= 5:
        return sorted(items)[k]
    groups = [items[i:i+5] for i in range(0, len(items), 5)]
    pivot = kth([sorted(g)[len(g)//2] for g in groups], len(groups)//2)
    lower = [x for x in items if x < pivot]
    if k < len(lower):
        return kth(lower, k)
    if k == len(lower):
        return pivot
    return kth([x for x in items if x > pivot], k-len(lower)-1)


class Cheapest:
    def __init__(self, budget):
        self.budget = budget
        self.items = []

    def compact(self):
        if 0 < self.budget < len(self.items):
            cutoff = kth(self.items, self.budget-1)
            self.items = [x for x in self.items if x <= cutoff]
        return self.items

    def add(self, entry):
        if self.budget:
            self.items.append(entry)
            if len(self.items) == 2*self.budget:
                self.compact()


def quotas(count, budget, fill):
    """Original shares clipped by capacity, or complete them by water filling."""
    groups = [i for i in reversed(range(len(count))) if count[i]]
    amount = [0]*len(count)
    if not groups:
        return amount
    if not fill:
        share, extra = divmod(budget, len(groups))
        for t, g in enumerate(groups):
            amount[g] = min(count[g], share + (t < extra))
        return amount
    queue = deque(groups)
    while budget and queue:
        g = queue.popleft()
        amount[g] += 1
        budget -= 1
        if amount[g] < count[g]:
            queue.append(g)
    return amount


def graph(components, n):
    """Convert a parent into an adjacency array rooted initially at center n."""
    adj = [[] for _ in range(n+1)]
    stack = [(n,c) for c in reversed(components)]
    while stack:
        parent, node = stack.pop()
        if isinstance(node, int):
            v = node
        else:
            v = len(adj)
            adj.append([])
            stack.extend((v,c) for c in reversed(node))
        adj[parent].append(v)
        adj[v].append(parent)
    return adj


def walk(adj, root):
    parent = [-2]*len(adj)
    parent[root] = -1
    order = []
    stack = [root]
    while stack:
        v = stack.pop()
        order.append(v)
        for w in reversed(adj[v]):
            if w != parent[v]:
                parent[w] = v
                stack.append(w)
    return order, parent


def summaries(adj, root, pos):
    """Count, first and last DFS position of every oriented subtree."""
    n = len(pos)
    order, prev = walk(adj, root)
    data = [(1,pos[v],pos[v]) if v < n else (0,n,-1)
            for v in range(len(adj))]
    for v in reversed(order[1:]):
        p = prev[v]
        a, lo, hi = data[p]
        b, low, high = data[v]
        data[p] = a+b, min(lo,low), max(hi,high)
    return data


def join(parent, i, j):
    return [c for k,c in enumerate(parent) if k != i and k != j] + [(parent[i],parent[j])]


class Reference:
    def __init__(self, components, n, table):
        adj = graph(components, n)
        order, _ = walk(adj, 0)
        leaves = [v for v in order if v < n]
        self.pos = [0]*n
        for k,v in enumerate(leaves):
            self.pos[v] = k
        self.n = n
        self.table = table
        self.touched = []
        for size, lo, hi in summaries(adj, 0, self.pos):
            if 2 <= size <= n-2:
                idx = n*lo + hi
                self.touched.append(idx)
                table[idx] = 1

    def contains(self, rec):
        size, low, high = rec
        return size == high-low+1 and self.table[self.n*low+high]

    def release(self):
        for index in self.touched:
            self.table[index] = 0


class ParentIndex:
    def __init__(self, components, ref):
        n = ref.n
        self.ref = ref
        adj = graph(components, n)
        rooted = summaries(adj, 0, ref.pos)
        self.shared = sum(ref.contains(s) for s in rooted if 2 <= s[0] <= n-2)
        central = summaries(adj, n, ref.pos)
        self.block = [central[v] for v in adj[n]]
        # Extract only three extrema; sorting even the r block summaries is unnecessary.
        self.small = self.best_three(1, False)
        self.large = self.best_three(2, True)
        # Anchor 0 is placed first in the reference traversal.
        self.anchor = next(i for i,s in enumerate(self.block) if s[1] == 0)

    def best_three(self, field, largest):
        best = []
        for i,record in enumerate(self.block):
            best.append((record[field], i))
            best.sort(reverse=largest)  # at most four constant-size records
            del best[3:]
        return best

    def tier(self, i, j):
        a, al, ah = self.block[i]
        b, bl, bh = self.block[j]
        if self.anchor in (i,j):
            left = next(v for v,k in self.small if k != i and k != j)
            right = next(v for v,k in self.large if k != i and k != j)
            side = self.ref.n-a-b, left, right
        else:
            side = a+b, min(al,bl), max(ah,bh)
        return len(self.ref.touched)-self.shared-int(self.ref.contains(side))


def history_order(records, parents, degree):
    """Stable integer radix order by (parent,i,j), independent of buffer layout."""
    for field,length in ((3,degree),(2,degree),(1,parents)):
        buckets = [[] for _ in range(length)]
        for row in records:
            buckets[row[field]].append(row)
        records = [row for bucket in buckets for row in bucket]
    return records


def select(parents, n, score, quality, diversity, *, fill=True, table=None):
    """Return selected (cost, parent, i, j) records in history order.

    Supply one reusable zeroed bytearray(n*n) for a sequence of layers. All
    parents must contain the same taxa and have identical central degree >= 4.
    """
    if quality < 0 or diversity < 0:
        raise ValueError("budgets must be nonnegative")
    if not parents or quality + diversity == 0:
        return []
    r = len(parents[0])
    if r < 4 or any(len(p) != r for p in parents):
        raise ValueError("all central degrees must be the same and at least four")

    def entries():
        for p in range(len(parents)):
            for i,j in combinations(range(r), 2):
                yield score(p,i,j), p,i,j

    quality_filter = Cheapest(quality)
    anchor = None
    for x in entries():
        quality_filter.add(x)
        if anchor is None or x < anchor:
            anchor = x
    quality_set = quality_filter.compact()
    if not diversity or len(quality_set) == len(parents)*r*(r-1)//2:
        return history_order(quality_set, len(parents), r)
    cutoff = max(quality_set, default=None)
    _,p,i,j = anchor
    if table is None:
        table = bytearray(n*n)
    ref = Reference(join(parents[p],i,j), n, table)
    try:
        indices = [ParentIndex(parent, ref) for parent in parents]
        count = [0]*(len(ref.touched)+1)
        def remaining():
            for x in entries():
                if cutoff is None or x > cutoff:
                    _,p,i,j = x
                    yield indices[p].tier(i,j),x
        for g,x in remaining():
            count[g] += 1
        amount = quotas(count, diversity, fill)
        filters = [Cheapest(b) for b in amount]
        for g,x in remaining():
            filters[g].add(x)
        chosen = quality_set + [x for f in filters for x in f.compact()]
        return history_order(chosen, len(parents), r)
    finally:
        ref.release()
