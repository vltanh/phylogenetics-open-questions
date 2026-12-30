"""Exhaustive finite audit of the distance and supported-triple identities."""
from itertools import combinations, product
from functools import reduce
from operator import and_


def trees(n):
    """All unrooted binary trees, inserting the largest leaf into each edge."""
    family = [[(0, -1), (1, -1), (2, -1)]]
    for leaf in range(3, n):
        node = 1 - leaf
        family = [edges[:i] + edges[i+1:] + [(a, node), (b, node), (leaf, node)]
                  for edges in family for i, (a, b) in enumerate(edges)]
    return family


def splits(edges, n):
    """Each cut is encoded by the taxa on one side of its edge."""
    adjacency = {}
    for a, b in edges:
        adjacency.setdefault(a, []).append(b)
        adjacency.setdefault(b, []).append(a)

    def side(a, parent):
        if 0 <= a < n:
            return 1 << a
        return sum(side(b, a) for b in adjacency[a] if b != parent)

    return [side(a, b) for a, b in edges]


def profile(edges, rows, n):
    sides = splits(edges, n)
    return [frozenset(min(cut & row, row ^ (cut & row)) for cut in sides
                      if min((cut & row).bit_count(), (row ^ (cut & row)).bit_count()) >= 2)
            for row in rows]


def mask(values):
    return sum(1 << i for i, value in enumerate(values) if value)


def minimal(supports):
    return {x for x in supports if not any(y != x and y & x == y for y in supports)}


def check(n, sizes):
    rows = [s for s in range(1 << n) if s.bit_count() in sizes]
    words = [profile(tree, rows, n) for tree in trees(n)]
    differences = {mask(a != b for a, b in zip(first, second))
                   for first, second in combinations(words, 2)}
    cuts = set()
    for labels in product(range(4), repeat=n):
        if len(set(labels)) != 4:
            continue
        blocks = [mask(label == value for label in labels) for value in range(4)]
        cuts.add(mask(all(row & part for part in blocks) for row in rows))
    # Antichain equality checks weighted distances for all nonnegative weights.
    assert minimal(differences) == minimal(cuts)
    elementary = [mask(row & triple == triple and row != triple for row in rows)
                  for triple in range(1 << n) if triple.bit_count() == 3]
    bad = []
    for indices in combinations(range(len(rows)), 4):
        selected = [rows[i] for i in indices]
        if reduce(and_, selected) == 0 and all(reduce(and_, t) for t in combinations(selected, 3)):
            bad.append(sum(1 << i for i in indices))
    certified = gaps = 0
    for available in range(1 << len(rows)):
        distance = min((cut & available).bit_count() for cut in cuts)
        degree = min((e & available).bit_count() for e in elementary)
        assert distance <= degree
        if not any(available & obstruction == obstruction for obstruction in bad):
            certified += 1
            assert distance == degree
        gaps += distance != degree
    print(f"n={n}, trees={len(words)}, profiles={1 << len(rows)}, "
          f"intersection-certified={certified}, positive gaps={gaps}")


if __name__ == "__main__":
    check(4, {3, 4})
    check(5, {3, 4, 5})
    check(6, {4})
