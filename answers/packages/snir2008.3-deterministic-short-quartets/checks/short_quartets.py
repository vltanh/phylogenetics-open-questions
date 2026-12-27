"""Deterministic short-quartet selection on a finite weighted guide tree."""

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, groupby
from math import ceil, comb


class Radii:
    def __init__(self, entries, integer_range):
        if integer_range:
            buckets = [[] for _ in range(integer_range)]
            for distance, leaf in entries:
                buckets[distance].append(leaf)
            self.leaves = []
            self.ends = []
            self.distances = []
            for radius, bucket in enumerate(buckets):
                self.leaves.extend(bucket)
                self.distances.extend([radius] * len(bucket))
                self.ends.append(len(self.leaves))
        else:
            entries.sort()
            self.distances = [distance for distance, _ in entries]
            self.leaves = [leaf for _, leaf in entries]
            self.ends = None

    def within(self, radius):
        if radius < 0:
            return []
        end = (self.ends[min(radius, len(self.ends) - 1)] if self.ends is not None
               else bisect_right(self.distances, radius))
        return self.leaves[:end]


class Guide:
    def __init__(self, edges):
        original = defaultdict(list)
        for u, v, length in edges:
            if u == v or length <= 0:
                raise ValueError("Require a tree with strictly positive edge lengths")
            original[u].append((v, length))
            original[v].append((u, length))
        if not original or sum(map(len, original.values())) != 2 * (len(original) - 1):
            raise ValueError("Require a connected tree")
        vertices = set()
        stack = [next(iter(original))]
        while stack:
            u = stack.pop()
            if u not in vertices:
                vertices.add(u)
                stack.extend(v for v, _ in original[u])
        if len(vertices) != len(original) or any(len(ns) not in (1, 3) for ns in original.values()):
            raise ValueError("Require an unrooted binary tree")
        for neighbors in original.values():
            neighbors.sort()
        self.original = original
        self.leaves = sorted(v for v, ns in original.items() if len(ns) == 1)
        if len(self.leaves) < 4:
            raise ValueError("Require at least four leaves")
        self.leaf_set = set(self.leaves)
        self.unit = all(w == 1 for ns in original.values() for _, w in ns)
        self.graph = original
        if self.unit:
            self.graph = defaultdict(list)
            midpoint = max(original) + 1
            for u in sorted(original):
                for v, _ in original[u]:
                    if u < v:
                        self.graph[u].append((midpoint, 1))
                        self.graph[v].append((midpoint, 1))
                        self.graph[midpoint].extend([(u, 1), (v, 1)])
                        midpoint += 1
            for neighbors in self.graph.values():
                neighbors.sort()
        self.groups = self.build_groups()
        self.distances = {}
        self.pairs = self.build_pairs()

    def build_groups(self):
        groups = {}
        for u, neighbors in self.graph.items():
            directions = {}
            for v, w in neighbors:
                entries = []
                stack = [(v, u, w)]
                while stack:
                    x, parent, distance = stack.pop()
                    if x in self.leaf_set:
                        entries.append((distance, x))
                    stack.extend((y, x, distance + length) for y, length in self.graph[x] if y != parent)
                directions[v] = Radii(entries, len(self.graph) if self.unit else 0)
            groups[u] = directions
        return groups

    def build_pairs(self):
        # The exit marker lets one DFS reuse its root-to-current-vertex path.
        buckets = [[] for _ in range(len(self.graph))] if self.unit else None
        pairs = []
        for u in self.leaves:
            path = []
            depths = []
            row = {}
            midpoint_by_leaf = {}
            stack = [(u, None, 0, True)]
            while stack:
                x, parent, depth, entering = stack.pop()
                if not entering:
                    path.pop()
                    depths.pop()
                    continue
                path.append(x)
                depths.append(depth)
                stack.append((x, parent, depth, False))
                if x in self.leaf_set and u < x:
                    row[x] = depth
                    if self.unit:
                        radius = depth // 2
                        midpoint_by_leaf[x] = (depth, u, x, radius, path[radius], None)
                    else:
                        radius = Fraction(depth, 2)
                        i = bisect_left(depths, radius)
                        if depths[i] == radius:
                            pairs.append((depth, u, x, radius, path[i], None))
                        else:
                            pairs.append((depth, u, x, radius, path[i - 1],
                                          (path[i], radius - depths[i - 1], depths[i] - radius)))
                stack.extend((y, x, depth + w, True) for y, w in self.graph[x] if y != parent)
            self.distances[u] = row
            if self.unit:
                for x in self.leaves:
                    if x in midpoint_by_leaf:
                        pair = midpoint_by_leaf[x]
                        buckets[pair[0]].append(pair)
        return [pair for bucket in buckets for pair in bucket] if self.unit else sorted(pairs)

    def distance(self, u, v):
        if u == v:
            return 0
        return self.distances[min(u, v)][max(u, v)]

    def inside(self, center, radius, interior_edge):
        if interior_edge is None:
            for direction in self.groups[center].values():
                yield from direction.within(radius)
            return
        other, to_center, to_other = interior_edge
        for end, exclude, bound in ((center, other, radius - to_center),
                                    (other, center, radius - to_other)):
            for neighbor, direction in self.groups[end].items():
                if neighbor != exclude:
                    yield from direction.within(bound)
            if end in self.leaf_set and bound >= 0:
                yield end

    def ordered(self, max_diameter=None):
        """Yield four leaf labels in increasing diameter, with deterministic ties."""
        scale = 2 if self.unit else 1
        for diameter, u, v, radius, center, interior_edge in self.pairs:
            if max_diameter is not None and diameter > scale * max_diameter:
                break
            others = [x for x in self.inside(center, radius, interior_edge) if x != u and x != v]
            for w, x in combinations(others, 2):
                quartet = tuple(sorted((u, v, w, x)))
                for a, b in combinations(quartet, 2):
                    if (a, b) == (u, v):
                        yield quartet
                        break
                    if self.distance(a, b) == diameter:
                        break

    def histogram(self):
        """Return the exact diameter distribution of all four-subsets."""
        if not self.unit:
            return self.weighted_histogram()
        counts = Counter()
        for directions in self.groups.values():
            inside = 0
            for radius in range(1, len(self.graph)):
                boundary = [group.ends[radius] - group.ends[radius - 1]
                            for group in directions.values()]
                contribution = spanning_count(inside, boundary)
                if contribution:
                    counts[radius] += contribution
                # Leaves at distance zero cannot be a positive-radius diameter center.
                inside += sum(boundary)
        return dict(counts)

    def weighted_histogram(self):
        midpoints = []
        for _, _, _, radius, center, interior in self.pairs:
            if interior is None:
                midpoints.append((center, center, 0, 0, radius))
            else:
                other, to_center, to_other = interior
                if center > other:
                    center, other = other, center
                    to_center, to_other = to_other, to_center
                midpoints.append((center, other, to_center, to_other, radius))

        counts = Counter()
        for (a, b, to_a, to_b, radius), _ in groupby(sorted(midpoints)):
            if a == b:
                sides = [[(g, radius)] for g in self.groups[a].values()]
            else:
                sides = [[(g, radius - offset) for neighbor, g in self.groups[end].items()
                          if neighbor != exclude]
                         for end, exclude, offset in ((a, b, to_a), (b, a, to_b))]
            before = []
            through = []
            for side in sides:
                before.append(sum(bisect_left(group.distances, bound) for group, bound in side))
                through.append(sum(bisect_right(group.distances, bound) for group, bound in side))
            if a != b:
                for i, (end, offset) in enumerate(((a, to_a), (b, to_b))):
                    if end in self.leaf_set:
                        before[i] += offset < radius
                        through[i] += offset <= radius
            contribution = spanning_count(sum(before), [j - i for i, j in zip(before, through)])
            if contribution:
                counts[2 * radius] += contribution
        return dict(counts)

    def representatives(self):
        """Use nearest leaves with label ties in each of four edge directions."""
        if self.unit:
            midpoint_of = {}
            for u, neighbors in self.original.items():
                for midpoint, _ in self.graph[u]:
                    for v, _ in self.graph[midpoint]:
                        if u != v:
                            midpoint_of[u, v] = midpoint
        result = set()
        for u, ns in self.original.items():
            for v, _ in ns:
                if u >= v or len(ns) != 3 or len(self.original[v]) != 3:
                    continue
                picks = []
                for end, exclude in ((u, v), (v, u)):
                    skip = midpoint_of[end, exclude] if self.unit else exclude
                    for neighbor, group in self.groups[end].items():
                        if neighbor == skip:
                            continue
                        nearest = group.distances[0]
                        count = bisect_right(group.distances, nearest)
                        picks.append(min(group.leaves[:count]))
                result.add(tuple(sorted(picks)))
        return result

    def select(self, budget, retain_representatives=False, mandatory=()):
        if not 0 <= budget <= comb(len(self.leaves), 4):
            raise ValueError("Quartet budget is out of range")
        forced = self.representatives() if retain_representatives else set()
        for quartet in mandatory:
            leaves = set(quartet)
            if len(leaves) != 4 or not leaves <= self.leaf_set:
                raise ValueError("Each mandatory quartet must contain four guide leaves")
            forced.add(tuple(sorted(leaves)))
        if budget < len(forced):
            raise ValueError("Budget is smaller than the mandatory set")
        answer = sorted(forced)
        if len(answer) == budget:
            return answer
        ranks = {leaf: rank for rank, leaf in enumerate(self.leaves)}
        trie = [None] * len(ranks)
        for quartet in forced:
            node = trie
            for leaf in quartet[:-1]:
                rank = ranks[leaf]
                if node[rank] is None:
                    node[rank] = [None] * len(ranks)
                node = node[rank]
            node[ranks[quartet[-1]]] = True

        def required(quartet):
            node = trie
            for leaf in quartet:
                node = node[ranks[leaf]]
                if node is None:
                    return False
            return True

        for quartet in self.ordered():
            if not required(quartet):
                answer.append(quartet)
                if len(answer) == budget:
                    break
        return answer

    def expected_size_budget(self, base, retain_representatives=False):
        base = Fraction(base)
        if base < 1:
            raise ValueError("Require a sampling base of at least one")
        if not self.unit:
            raise ValueError("Exact rational calibration uses the original unit-edge rule")
        expected = sum(count / base ** d for d, count in self.histogram().items())
        floor = len(self.leaves) - 3 if retain_representatives else 0
        return max(floor, ceil(expected))


def spanning_count(inside, boundary):
    return (comb(inside + sum(boundary), 4)
            - sum(comb(inside + count, 4) for count in boundary)
            + (len(boundary) - 1) * comb(inside, 4))
