"""Constant time tree queries with sparse tables and extended ladders.

This reference index spends O(m log(m+1)) time and space on a tree of
size m. The linear preprocessing bound uses the cited linear-space indexes.
"""


class TreeIndex:
    def __init__(self, tree, root=0):
        n = len(tree)
        self.depth = depth = [0] * n
        self.parent = parent = [-1] * n
        self.order = order = [root]
        parent[root] = root
        for u in order:
            for v in tree[u]:
                if v == parent[u]:
                    continue
                if parent[v] != -1:
                    raise ValueError("The incidence graph contains a cycle")
                parent[v] = u
                depth[v] = depth[u] + 1
                order.append(v)
        if len(order) != n:
            raise ValueError("The incidence graph is disconnected")

        # The lowest common ancestor minimizes depth on the Euler interval.
        tour = [root]
        self.start = [0] * n
        stack = [(root, iter(tree[root]))]
        while stack:
            u, children = stack[-1]
            v = next(children, None)
            if v is None:
                stack.pop()
                if stack:
                    tour.append(parent[u])
            elif v != parent[u]:
                stack.append((v, iter(tree[v])))
                self.start[v] = len(tour)
                tour.append(v)
        self.ranges = [tour]
        span = 1
        while span * 2 <= len(tour):
            prev = self.ranges[-1]
            self.ranges.append(
                [u if depth[u] <= depth[v] else v for u, v in zip(prev, prev[span:])]
            )
            span *= 2

        # Jump by a power of two, then use the destination's ladder.
        self.jumps = [parent]
        for _ in range(1, n.bit_length()):
            prev = self.jumps[-1]
            self.jumps.append([prev[u] for u in prev])
        height = [0] * n
        heavy = [None] * n
        for u in reversed(order[1:]):
            p = parent[u]
            if height[u] + 1 > height[p]:
                height[p] = height[u] + 1
                heavy[p] = u
        self.loc = [None] * n
        for u in order:
            if self.loc[u] is not None:
                continue
            ladder = []
            v = u
            for _ in range(min(height[u] + 1, depth[u])):
                v = parent[v]
                ladder.append(v)
            ladder.reverse()
            v = u
            while v is not None:
                self.loc[v] = (ladder, len(ladder))
                ladder.append(v)
                v = heavy[v]

    def lca(self, u, v):
        a, b = sorted((self.start[u], self.start[v]))
        power = (b - a + 1).bit_length() - 1
        row = self.ranges[power]
        i, j = row[a], row[b + 1 - (1 << power)]
        return i if self.depth[i] < self.depth[j] else j

    def climb(self, u, steps):
        if not 0 <= steps <= self.depth[u]:
            raise ValueError("No such ancestor")
        if not steps:
            return u
        power = steps.bit_length() - 1
        v = self.jumps[power][u]
        ladder, i = self.loc[v]
        return ladder[i - (steps - (1 << power))]

    def hop(self, u, v):
        if u == v:
            raise ValueError("First hop requires distinct vertices")
        if self.lca(u, v) != u:
            return self.parent[u]
        return self.climb(v, self.depth[v] - self.depth[u] - 1)

    def median(self, u, v, w):
        roots = self.lca(u, v), self.lca(v, w), self.lca(w, u)
        return max(roots, key=self.depth.__getitem__)

    def distance(self, u, v):
        return self.depth[u] + self.depth[v] - 2 * self.depth[self.lca(u, v)]

    def split(self, a, b, c, d):
        dist = self.distance
        sums = (
            dist(a, b) + dist(c, d),
            dist(a, c) + dist(b, d),
            dist(a, d) + dist(b, c),
        )
        if len(set(sums)) == 1:
            return None
        low = min(sums)
        if sums.count(low) != 1:
            raise AssertionError("Invalid tree distances")
        return sums.index(low)
