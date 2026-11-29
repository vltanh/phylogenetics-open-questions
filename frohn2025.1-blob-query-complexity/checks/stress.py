"""Targeted deterministic checks for repeated compression and large stems.

Trees are constructed directly, not enumerated. The oracle uses four-point
comparisons of independently computed graph distances. Expected output is
the intersection of the original trees' edge splits. Oracle preparation
and expected-output computation are test work, outside reconstruction.
"""

import random

from reconstruct import Reconstructor, split, tree_splits


def attach(tree, taxon, beside):
    """Attach a new taxon by subdividing an existing pendant edge."""
    neighbour = next(iter(tree[beside]))
    fresh = min(tree) - 1
    tree[beside].remove(neighbour)
    tree[neighbour].remove(beside)
    tree[beside].add(fresh)
    tree[neighbour].add(fresh)
    tree[fresh] = {beside, neighbour, taxon}
    tree[taxon] = {fresh}


def caterpillar(n):
    tree = {0: {1}, 1: {0}}
    # The first internal label must be negative.
    for taxon in range(2, n):
        attach(tree, taxon, taxon - 1)
    return tree


def balanced(n):
    tree, next_internal = {}, -1

    def build(taxa):
        nonlocal next_internal
        if len(taxa) == 1:
            tree[taxa[0]] = set()
            return taxa[0]
        vertex = next_internal
        next_internal -= 1
        middle = len(taxa) // 2
        left, right = build(taxa[:middle]), build(taxa[middle:])
        tree[vertex] = {left, right}
        tree[left].add(vertex)
        tree[right].add(vertex)
        return vertex

    root = build(list(range(n)))
    left, right = tree.pop(root)
    tree[left].remove(root)
    tree[right].remove(root)
    tree[left].add(right)
    tree[right].add(left)
    return tree


def relocation_family(n):
    # The first n-2 taxa have one common caterpillar. Taxon n-2 occurs at
    # opposite ends in the two trees; inserting it last among these taxa
    # contracts the entire old internal path. Taxon n-1 then tests insertion
    # at the resulting high-degree vertex.
    original = caterpillar(n - 2)
    result = []
    for beside in (0, n - 3):
        tree = {v: set(neighbours) for v, neighbours in original.items()}
        attach(tree, n - 2, beside)
        attach(tree, n - 1, 0)
        result.append(tree)
    return result


def leaf_distances(tree, n):
    result = []
    for start in range(n):
        distances, queue = {start: 0}, [start]
        for vertex in queue:
            for neighbour in tree[vertex]:
                if neighbour not in distances:
                    distances[neighbour] = distances[vertex] + 1
                    queue.append(neighbour)
        result.append([distances[taxon] for taxon in range(n)])
    return result


def quartet(distance, a, b, c, d):
    pairings = (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))
    scores = [distance[p[0]][p[1]] + distance[q[0]][q[1]]
              for p, q in pairings]
    minimum = min(scores)
    assert scores.count(minimum) == 1, "The source trees are binary"
    return split(*pairings[scores.index(minimum)])


class ObservedReconstructor(Reconstructor):
    def __init__(self, oracle):
        super().__init__(oracle)
        self.max_rounds = self.max_contracted = self.max_degree = 0

    def insert(self, tree, taxon):
        old_rounds, old_contractions = self.rounds, self.contractions
        self.max_degree = max(self.max_degree, max(map(len, tree.values())))
        super().insert(tree, taxon)
        self.max_rounds = max(self.max_rounds, self.rounds - old_rounds)
        self.max_contracted = max(self.max_contracted,
                                  self.contractions - old_contractions)
        self.max_degree = max(self.max_degree, max(map(len, tree.values())))


def check(family, n, order):
    distances = [leaf_distances(tree, n) for tree in family]
    expected = set.intersection(*(tree_splits(tree) for tree in family))

    def oracle(a, b, c, d):
        answers = {quartet(distance, a, b, c, d) for distance in distances}
        return next(iter(answers)) if len(answers) == 1 else None

    rec = ObservedReconstructor(oracle)
    result = rec.reconstruct(order)
    assert tree_splits(result) == expected, (n, order)
    assert rec.calls <= 14 * n * n
    assert rec.contractions <= n - 3
    return rec


def main():
    cases = max_calls = max_rounds = max_contracted = max_degree = 0
    for n in (16, 32, 64):
        shuffled = list(range(n))
        random.Random(20261129 + n).shuffle(shuffled)
        orders = [list(range(n)), list(reversed(range(n))), shuffled]
        families = [([balanced(n)], "balanced"),
                    ([caterpillar(n)], "caterpillar"),
                    (relocation_family(n), "relocation")]
        for family, name in families:
            for order in orders:
                rec = check(family, n, order)
                cases += 1
                max_calls = max(max_calls, rec.calls)
                max_rounds = max(max_rounds, rec.max_rounds)
                max_contracted = max(max_contracted, rec.max_contracted)
                max_degree = max(max_degree, rec.max_degree)
                if name == "relocation" and order == list(range(n)):
                    assert rec.max_contracted == n - 5
                    assert rec.max_degree == n - 1
    # Assert the intended coverage, not just final topology agreement.
    assert max_rounds >= 4
    assert max_contracted >= 59
    assert max_degree >= 63
    print(f"Verified {cases} targeted stress cases at 16,32,64 taxa; "
          f"largest query count {max_calls}.")
    print(f"Coverage: {max_rounds} search rounds in one insertion; "
          f"{max_contracted} weak edges contracted in one insertion; "
          f"maximum degree {max_degree}.")


if __name__ == "__main__":
    main()
