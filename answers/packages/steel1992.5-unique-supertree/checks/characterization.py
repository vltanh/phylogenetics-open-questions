"""Exhaust all restricted fill-edge sets on small coloured intersection graphs."""
from itertools import combinations
from verify import edge_trees, masks, orientations, query


def chordal(rows):
    alive = set(range(len(rows)))
    while alive:
        for vertex in alive:
            neighbours = rows[vertex] & alive
            if all((neighbours - {x}) <= rows[x] for x in neighbours):
                break
        else:
            return False
        alive.remove(vertex)
    return True


def exactly_one_minimal(qs):
    # A finite family of sets has a unique minimal member precisely when its
    # intersection belongs to it. Exhaustion includes all chordal fillings.
    sides = [set(pair) for a, b, c, d in qs for pair in ((a, b), (c, d))]
    base = [set() for _ in sides]
    allowed = []
    for i, j in combinations(range(len(sides)), 2):
        if sides[i] & sides[j]:
            base[i].add(j)
            base[j].add(i)
        elif i // 2 != j // 2:
            allowed.append((i, j))

    def valid(mask):
        rows = [s.copy() for s in base]
        for pos, (i, j) in enumerate(allowed):
            if mask & (1 << pos):
                rows[i].add(j)
                rows[j].add(i)
        return chordal(rows)

    intersection = None
    for mask in range(1 << len(allowed)):
        if valid(mask):
            intersection = mask if intersection is None else intersection & mask
    return intersection is not None and valid(intersection)


def test():
    n = 5
    trees = [[s for s in masks(t, n) if 2 <= len(s) <= n-2] for t in edge_trees(n)]
    universe = [q for cell in combinations(range(n), 4) for q in orientations(cell)]
    total = 0
    for count in range(4):
        for qs in combinations(universe, count):
            parents = [t for t in trees if all(query(t, q) for q in qs)]
            distinguished = any(all(any(query([side], q) and
                                     sum(query([s], q) for s in t) == 1 for q in qs)
                                    for side in t) for t in parents)
            completion = exactly_one_minimal(qs)
            assert (len(parents) == 1) == (distinguished and completion)
            total += 1
    print("Checked both chordal-criterion conditions on", total, "profiles of up to three quartets on five labels.")


if __name__ == "__main__":
    test()
