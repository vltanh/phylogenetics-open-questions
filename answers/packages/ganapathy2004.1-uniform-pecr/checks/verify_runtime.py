"""Enumerate the reference sampler's actual random choices with exact weights."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from uniform_pecr import Sampler


class MoreChoices(Exception):
    def __init__(self, choices):
        self.choices = choices


class AcceptanceTicket:
    def __init__(self, bound):
        self.bound = bound

    def __ge__(self, threshold):
        assert 0 <= threshold <= self.bound
        choices = []
        if threshold:
            choices.append((0, Q(threshold, self.bound)))
        if threshold < self.bound:
            choices.append((threshold, Q(self.bound - threshold, self.bound)))
        raise MoreChoices(choices)


class ChoiceStream:
    def __init__(self, choices, upper):
        self.choices = iter(choices)
        self.upper = upper

    def randrange(self, bound):
        try:
            value = next(self.choices)
        except StopIteration:
            if bound > self.upper:
                return AcceptanceTicket(bound)
            raise MoreChoices([(v, Q(1, bound)) for v in range(bound)]) from None
        assert 0 <= value < bound
        return value

    def sample(self, population, count):
        try:
            result = next(self.choices)
        except StopIteration:
            alternatives = tuple(permutations(population, count))
            raise MoreChoices([(a, Q(1, len(alternatives))) for a in alternatives]) from None
        assert len(result) == count and len(set(result)) == count and all(v in population for v in result)
        return result

    def choice(self, population):
        return population[self.randrange(len(population))]


def tree_splits(edges, leaf_count):
    """Use a rooted traversal and integer leaf masks to encode internal splits."""
    nodes = defaultdict(list)
    for a, b in edges:
        nodes[a].append(b)
        nodes[b].append(a)
    leaves = {v for v, adjacent in nodes.items() if len(adjacent) == 1}
    assert leaves == set(range(leaf_count))
    anchor = nodes[0][0]
    assert all(len(adjacent) in (1, 3) for adjacent in nodes.values())
    seen = set()
    splits = set()

    def collect(node, parent):
        assert node not in seen
        seen.add(node)
        if node in leaves:
            return 1 << node
        mask = 0
        for other in nodes[node]:
            if other == parent:
                continue
            descendants = collect(other, node)
            if descendants.bit_count() >= 2:
                splits.add(descendants)
            mask |= descendants
        return mask

    assert collect(anchor, 0) == (1 << leaf_count) - 2
    assert len(seen) + 1 == len(nodes)
    return frozenset(splits)


def reference_trees(n):
    """Construct trees by inserting each new leaf into an old edge."""
    trees = [((0, n), (1, n), (2, n))]
    for k in range(3, n):
        vertex = n + k - 2
        next_level = []
        for edges in trees:
            for j, (u, v) in enumerate(edges):
                next_level.append(edges[:j] + edges[j + 1:] +
                                  ((u, vertex), (v, vertex), (k, vertex)))
        trees = next_level
    return trees


def independent_ticket_intervals(edges, radii):
    degree = Counter(v for e in edges for v in e)
    interior = [edge for edge in edges if all(degree[v] == 3 for v in edge)]
    touching = sum(bool(set(a) & set(b)) for a, b in combinations(interior, 2))
    m = len(interior)
    widths = []
    for r in sorted(radii):
        widths.append(comb(m, r) * (1 << r))
        if r > 1 and touching:
            widths.append(touching * comb(m - 2, r - 2) * prod(range(3, 2 * r + 2, 2)))
    left = 0
    for width in widths:
        yield left, width
        left += width


def iterate_runtime(tree, radii, n):
    sampler = Sampler(tree, radii)
    intervals = list(independent_ticket_intervals(tree, radii))
    total = sum(width for _, width in intervals)
    assert sampler.total == total
    assert [row.weight for row in sampler.rows] == [width for _, width in intervals]
    output = defaultdict(Q)
    for ticket, width in intervals:
        initial_mass = Q(width, total)
        branches = [((ticket,), initial_mass)]
        while branches:
            choices, mass = branches.pop()
            try:
                patch = sampler.attempt(ChoiceStream(choices, 2 * (n - 3) + 1))
            except MoreChoices as draw:
                branches.extend((choices + (value,), mass * probability)
                                for value, probability in draw.choices)
                continue
            observed = None if patch is None else tree_splits(patch.apply(
                tuple(tuple(sorted(e)) for e in tree)), n)
            output[observed] += mass
    assert sum(output.values()) == 1
    return output, total


def verify():
    for n in (5, 6, 7):
        trees = reference_trees(n)
        all_splits = {tree_splits(t, n) for t in trees}
        assert len(all_splits) == prod(range(3, 2 * n - 4, 2))
        starts = [trees[0], trees[len(trees) // 3]]
        if n == 6:
            # The center has three cherries and a degree-three internal vertex.
            starts.append(((0, 6), (1, 6), (2, 7), (3, 7), (4, 8), (5, 8),
                           (6, 9), (7, 9), (8, 9)))
        for tree in starts:
            old = tree_splits(tree, n)
            for radii in ({1, 2}, {n - 3}, {1, n - 3}):
                distribution, total = iterate_runtime(tree, radii, n)
                expected = {key for key in all_splits if len(old - key) in radii}
                assert set(distribution) - {None} == expected
                assert all(distribution[key] == Q(1, total) for key in expected)
    print("Exact end-to-end random-choice replay agrees with the independent RF spectrum")


if __name__ == "__main__":
    verify()
