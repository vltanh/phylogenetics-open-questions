"""Check the noncrossing width bound by exact enumeration of graph orders."""

from functools import cache
from itertools import combinations, product

@cache
def width(vertices, edges):
    if not vertices:
        return 0
    choices = []
    for vertex in vertices:
        neighbors = {j if i == vertex else i for i, j in edges if vertex in (i, j)}
        survivors = tuple(w for w in vertices if w != vertex)
        kept = {edge for edge in edges if vertex not in edge}
        fill = set(combinations(sorted(neighbors), 2))
        choices.append(max(len(neighbors), width(survivors, tuple(sorted(kept | fill)))))
    return min(choices)

if __name__ == "__main__":
    for n in range(1, 7):
        vertices = tuple(range(n))
        pairs = tuple(combinations(vertices, 2))
        crossed = set()
        for i, j, k, l in combinations(vertices, 4):
            crossed.add(((i, k), (j, l)))
        checked = 0
        for mask in product((False, True), repeat=len(pairs)):
            contacts = {edge for edge, present in zip(pairs, mask) if present}
            if any(left in contacts and right in contacts for left, right in crossed):
                continue
            path = set(zip(vertices, vertices[1:]))
            assert width(vertices, tuple(sorted(contacts | path))) <= 2
            checked += 1
        print(n, checked)
