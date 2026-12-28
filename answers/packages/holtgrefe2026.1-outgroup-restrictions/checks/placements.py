"""Check binary parent codes, orbit constraints and the rooted trinet comparison."""

from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from decks import validate
from outgroup import Rooted, reachable, rooted_neighbors


def origin_actions(parents):
    """Use -1 for the source and index the reticulations topologically."""
    labels = set(range(len(parents)))
    free = sorted(labels.intersection(a for pair in parents for a in pair), reverse=True)
    group = []
    for images in permutations(free):
        f = dict(zip(free, images))
        f.update((x, x) for x in labels.difference(free))
        f[-1] = -1
        if all(tuple(sorted(f[p] for p in parents[x])) == parents[f[x]] for x in labels):
            group.append(f)
    heads = {x: next(y for y in labels if x in parents[y]) for x in free}
    codes = {tuple(parents[f[heads[x]]].index(f[x]) for x in free[:-1]) for f in group}
    assert len(codes) == len(group) <= 2 ** max(len(free) - 1, 0)
    return group, free


def check_permutations():
    tested = 0
    for rank in range(2, 6):
        for parents in product(*(combinations_with_replacement(range(-1, j), 2)
                                 for j in range(rank))):
            group, free = origin_actions(parents)
            tested += 1
            if len(group) == 1:
                continue
            for destination in permutations(free):
                full = group
                sample = []
                for x, y in zip(free, destination):
                    part = [f for f in full if f[x] == y]
                    if len(part) < len(full):
                        assert 2 * len(part) <= len(full)
                        sample.append((x, y))
                    full = part
                assert len(sample) <= max(len(free), 1)
                assert full == [f for f in group if all(f[x] == y for x, y in sample)]
                assert full == [f for f in group if all(f[x] == y
                                                          for x, y in zip(free, destination))]
    print("Origin digraphs checked", tested)


def mirrored(rank, skew):
    """Build two coloured copies with one pendant child per terminal head."""
    leaves = {f"t{i}": rank + 1 + i for i in range(rank)}
    arcs = {(i + 1, a) for i, a in enumerate(leaves.values())}
    sides = []
    fresh = 2 * rank + 1

    def descend(parent, heads, arm):
        nonlocal fresh
        if len(heads) == 1:
            v = heads[0]
        else:
            v = fresh
            fresh += 1
            mid = 1 if skew else len(heads) // 2
            descend(v, heads[:mid], arm)
            descend(v, heads[mid:], arm)
        sides.append((parent, v, arm))
        arcs.add((parent, v))

    for arm in range(2):
        descend(0, tuple(range(1, rank + 1)), arm)
    return Rooted(0, leaves, frozenset(arcs)), sides


def decorate(base, left, right):
    leaves = base.leaves.copy()
    arcs = set(base.arcs)
    fresh = max(max(a, b) for a, b in arcs) + 1
    for label, (a, b, _) in zip(("x", "y"), (left, right)):
        if left == right and label == "y":
            a = fresh - 2
        arcs.remove((a, b))
        arcs.update(((a, fresh), (fresh, b), (fresh, fresh + 1)))
        leaves[label] = fresh + 1
        fresh += 2
    return Rooted(0, leaves, frozenset(arcs))


def compare_trinets():
    tested = 0
    for rank, skew in product((3, 4, 5, 6), (False, True)):
        tree, sides = mirrored(rank, skew)
        for a, b in product(sides, repeat=2):
            dag = decorate(tree, a, b)
            assert validate(dag) == rank
            _, graph = rooted_neighbors(tree.arcs)
            below = reachable(a[1], graph)
            for w in tree.leaves:
                card = dag.rooted_restriction(("x", "y", w))
                parents, children = rooted_neighbors(card.arcs)
                h, = parents[card.leaves[w]]
                assert len(parents[h]) == 2
                assert (card.root in parents[h]) == (a[2] == b[2])
                if a == b and tree.leaves[w] in below:
                    p, = parents[card.leaves["x"]]
                    q, = parents[card.leaves["y"]]
                    assert p != q and q in reachable(p, children)
                tested += 1
    print("Mirror trinet comparisons checked", tested)


def disjoint_swaps():
    """Compare coherent copy choices against the local pair conditions."""
    indices = range(6)
    for regions in ((0, 0, 1, 1, 2, 2), (0, 0, 0, 0, 1, 1)):
        for required in product((False, True), repeat=len(indices)):
            pairs = all(required[i] == required[j] for i, j in combinations(indices, 2)
                        if regions[i] == regions[j])
            fit = any(all(flips[regions[i]] == required[i] for i in indices)
                      for flips in product((False, True), repeat=max(regions) + 1))
            assert pairs == fit


if __name__ == "__main__":
    check_permutations()
    compare_trinets()
    disjoint_swaps()
