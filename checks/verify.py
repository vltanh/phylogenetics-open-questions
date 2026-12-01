"""Compare the anchored oracle and enumeration to explicit unrooted edge insertions."""
from itertools import combinations, product
from random import Random
from parents import compatible, parents, prepare


def edge_trees(n):
    trees = [{(-1, i) for i in range(3)}]
    for new in range(3, n):
        vertex = 1 - new
        next_trees = []
        for tree in trees:
            for a, b in tree:
                next_trees.append((tree - {(a, b)}) | {(vertex, a), (vertex, b), (vertex, new)})
        trees = next_trees
    return trees


def masks(tree, n):
    adjacency = {}
    for a, b in tree:
        adjacency.setdefault(a, set()).add(b)
        adjacency.setdefault(b, set()).add(a)

    def reachable(a, b):
        seen = {a}
        todo = [b]
        while todo:
            cur = todo.pop()
            seen.add(cur)
            todo.extend(adjacency[cur] - seen)
        return frozenset(seen & set(range(n)))

    return [reachable(a, b) for a, b in tree]


def orientations(taxa):
    a, b, c, d = taxa
    return (a, b, c, d), (a, c, b, d), (a, d, b, c)


def query(sides, q):
    a, b, c, d = q
    return any((a in s) == (b in s) != (c in s) == (d in s) for s in sides)


def family(n):
    trees = edge_trees(n)
    cells = list(map(orientations, combinations(range(n), 4)))
    profiles = [frozenset(q for cell in cells for q in cell if query(masks(t, n), q)) for t in trees]
    return cells, profiles


def output_profile(root, anchor, cells):
    arcs = []
    next_vertex = -1

    def walk(t, par):
        nonlocal next_vertex
        if isinstance(t, int):
            arcs.append((par, t))
        else:
            here = next_vertex
            next_vertex -= 1
            arcs.append((par, here))
            for child in t:
                walk(child, here)
    walk(root, anchor)
    sides = masks(arcs, len({x for cell in cells for q in cell for x in q}))
    return frozenset(q for cell in cells for q in cell if query(sides, q))


def check(n, cells, profiles, qs, anchor):
    expected = {p for p in profiles if set(qs) <= p}
    actual = list(parents(range(n), qs, anchor))
    assert len(actual) == len(expected), (qs, anchor)
    assert {output_profile(t, anchor, cells) for t in actual} == expected


if __name__ == "__main__":
    cells, profiles = family(5)
    for choices in product(range(4), repeat=5):
        qs = [cells[i][j] for i, j in enumerate(choices) if j < 3]
        check(5, cells, profiles, qs, sum(choices) % 5)
    flat = [q for cell in cells for q in cell]
    for mask in range(1 << len(flat)):
        qs = {q for j, q in enumerate(flat) if mask & (1 << j)}
        anchor = min(range(5), key=lambda x: -sum(x in q for q in qs))
        assert compatible(prepare(range(5), qs, anchor), ()) == any(qs <= profile for profile in profiles)
    rng = Random(1992)
    cells, profiles = family(6)
    for i in range(160):
        source = sorted(rng.choice(profiles)) if i % 2 else [q for cell in cells for q in cell]
        qs = rng.sample(source, rng.randrange(2, min(13, len(source))))
        check(6, cells, profiles, qs, i % 6)
    steel = [(0, 1, 2, 5), (1, 2, 3, 4), (0, 3, 4, 5)]
    check(6, cells, profiles, steel, 0)
    print("32,768 complete feasibility tests on five taxa; 1,024 five-taxon enumeration tests;")
    print("160 six-taxon enumeration tests; Steel's p. 110 sample has", len(list(parents(range(6), steel, 0))), "binary parents.")
