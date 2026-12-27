"""Exact hardwired RF by streamed comparisons of forest leaf groups."""
from collections import Counter, deque
from fractions import Fraction
import json
import sys


class Side:
    """Topologically numbered rooted DAG and its forest of single-parent arcs."""

    def __init__(self, graph):
        self.out = graph["children"]
        n = len(self.out)
        if not n or n != len(graph["labels"]):
            raise ValueError("Expected one label slot per vertex and a root")
        self.nodes = range(n)
        self.sink = {}
        parents = [0] * n
        for v, row in enumerate(self.out):
            if len(row) != len(set(row)) or any(
                    type(w) is not int or not v < w < n for w in row):
                raise ValueError("Arcs must be unique and point forward")
            if v and not parents[v]:
                raise ValueError("Unreachable vertex")
            for w in row:
                parents[w] += 1
            label = graph["labels"][v]
            if row:
                if label is not None:
                    raise ValueError("Internal vertices must be unlabelled")
            elif type(label) not in (str, int) or label in self.sink:
                raise ValueError("Sinks require distinct string or integer labels")
            else:
                self.sink[label] = v
        self.tree = [[w for w in row if parents[w] == 1] for row in self.out]
        self.order = []
        self.low = [0] * n
        self.high = [0] * n
        self.own = [0] * n
        self.color = {}
        self.rep = {}
        self.local = [0] * n
        for root in self.nodes:
            if parents[root] == 1:
                continue
            start = len(self.order)
            members = []
            stack = [(root, False)]
            while stack:
                v, leaving = stack.pop()
                if leaving:
                    self.high[v] = len(self.order)
                    continue
                members.append(v)
                self.low[v] = len(self.order)
                stack.append((v, True))
                if not self.out[v]:
                    self.order.append(graph["labels"][v])
                stack.extend((w, False) for w in self.tree[v])
            size = len(self.order) - start
            if size:
                i = len(self.rep) + 1
                self.rep[i] = self.order[start]
                for z in self.order[start:]:
                    self.color[z] = i
                for v in members:
                    self.own[v] = i
                    if 0 < self.high[v] - self.low[v] < size:
                        self.local[v] = i

    def complete(self, universe):
        missing = len(self.rep) + 1
        for z in universe:
            if z not in self.color:
                self.color[z] = missing
                self.rep[missing] = z
                self.order.append(z)

    def masks(self, labels):
        bits = [0] * len(self.out)
        for pos, z in enumerate(labels):
            if z in self.sink:
                bits[self.sink[z]] |= 1 << pos
        for v in reversed(self.nodes):
            for w in self.out[v]:
                bits[v] |= bits[w]
        return bits

    def forest_masks(self, other, first, stop):
        inside = [0] * len(self.out)
        outside = inside.copy()
        for z, v in self.sink.items():
            j = other.color[z]
            if first <= j < stop:
                inside[v] = 1 << (j - first)
        for v in reversed(self.nodes):
            for w in self.tree[v]:
                inside[v] |= inside[w]
        for v in self.nodes:
            prev = outside[v]
            for w in self.tree[v]:
                outside[w] = prev
                prev |= inside[w]
            rest = 0
            for w in reversed(self.tree[v]):
                outside[w] |= rest
                rest |= inside[w]
        return inside, outside


def certificate(left, right):
    """Breadth-first scan forests on successive residual simple graphs."""
    offset = len(left.rep)
    vertices = offset + len(right.rep) + 1
    remaining = {}
    for z in left.order:
        remaining[left.color[z], offset + right.color[z]] = z
    selected = []
    for _ in range(3):
        adj = [[] for _ in range(vertices)]
        for a, b in remaining:
            adj[a].append(b)
            adj[b].append(a)
        seen = set()
        for root in range(1, vertices):
            if root in seen:
                continue
            seen.add(root)
            queue = deque([root])
            while queue:
                a = queue.popleft()
                for b in adj[a]:
                    if b not in seen:
                        seen.add(b)
                        queue.append(b)
                        selected.append(remaining.pop((min(a, b), max(a, b))))
    return selected


def blocks(seq, width):
    for i in range(0, len(seq), width):
        yield seq[i:i+width]


def splits(side, other, selected, width):
    # Zero means uniform, a positive value identifies a split, and -1 rejects.
    result = [0] * len(side.out)

    def record(v, bits, groups):
        if not bits or result[v] < 0:
            return
        first = groups[(bits & -bits).bit_length() - 1]
        last = groups[bits.bit_length() - 1]
        result[v] = first if first == last and result[v] in (0, first) else -1

    for labels in blocks(sorted(selected, key=other.color.get), width):
        groups = [other.color[z] for z in labels]
        actual = side.masks(labels)
        pivot = side.masks(other.rep[j] for j in groups)
        for v in side.nodes:
            record(v, actual[v] ^ pivot[v], groups)

    for groups in blocks(range(1, len(other.rep)+1), width):
        pivot = side.masks(other.rep[j] for j in groups)
        inside, outside = side.forest_masks(other, groups.start, groups.stop)
        for v in side.nodes:
            record(v, (inside[v] & ~pivot[v]) | (outside[v] & pivot[v]), groups)
    return result


def moments(side, other, remote, rank):
    # Subtract prefix summaries at the endpoints of the local DFS interval.
    events = [[] for _ in range(len(side.order)+1)]
    out = [(0, 0, 0)] * len(side.out)
    for v in side.nodes:
        if side.local[v] and remote[v] > 0:
            events[side.low[v]].append((v, -1))
            events[side.high[v]].append((v, 1))
    sums = [(0, 0, 0)] * (1 + len(other.rep))
    for p, batch in enumerate(events):
        for v, sign in batch:
            c, s, q = out[v]
            d, t, r = sums[remote[v]]
            out[v] = c + sign*d, s + sign*t, q + sign*r
        if p < len(side.order):
            z = side.order[p]
            j = other.color[z]
            d, t, r = sums[j]
            a = rank[z]
            sums[j] = d+1, t+a, r+a*a
    return out


def keys(a, b, width=None):
    left, right = Side(a), Side(b)
    left.complete(right.sink)
    right.complete(left.sink)
    selected = certificate(left, right)
    n = len(left.out) + len(right.out)
    if width is None:
        width = max(1, n.bit_length() // 2)
    if width < 1:
        raise ValueError("Positive batch size required")
    ids = [0] * n
    reps = list(left.rep.values()) + list(right.rep.values())
    for block in blocks(reps, width):
        data = left.masks(block) + right.masks(block)
        names = {}
        ids = [names.setdefault(pair, len(names)) for pair in zip(ids, data)]
    rank = {z: i for i, z in enumerate(left.order)}

    def rows(side, other, offset):
        remote = splits(side, other, selected, width)
        summary = moments(side, other, remote, rank)
        ans = []
        for v in side.nodes:
            i, j = side.local[v], remote[v]
            if j < 0:
                ans.append(None)
                continue
            if offset:
                i, j = j, i
            ans.append((ids[offset+v], i, j, summary[v]))
        return ans

    return rows(left, right, 0), rows(right, left, len(left.out))


def distance(a, b, width=None):
    x, y = keys(a, b, width)
    common = Counter(k for k in x if k is not None) & Counter(k for k in y if k is not None)
    return Fraction(len(x) + len(y), 2) - sum(common.values())


if __name__ == "__main__":
    print(distance(*json.load(sys.stdin)))
