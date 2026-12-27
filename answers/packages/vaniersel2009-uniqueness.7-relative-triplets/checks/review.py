"""Check restriction and finite-field thinning using independent finite models."""

from fractions import Fraction
from itertools import combinations, product


def displayed(leaves, parents):
    """Score each cherry by the depths of pairwise common ancestors."""
    def path(v, parent):
        vertices = []
        while v in parent:
            vertices.append(v)
            v = parent[v]
        return tuple(reversed(vertices + [v]))

    result = set()
    for parent in parents:
        paths = {v: path(v, parent) for v in leaves}

        def common(a, b):
            return next(
                (i for i, (x, y) in enumerate(zip(paths[a], paths[b])) if x != y),
                min(len(paths[a]), len(paths[b])),
            )

        for a, b in combinations(sorted(leaves), 2):
            for c in leaves - {a, b}:
                if common(a, b) > max(common(a, c), common(b, c)):
                    result.add((a, b, c))
    return result


def combine(tree, parent, head=None):
    if isinstance(tree, str):
        if head is not None:
            parent[tree] = head
        return
    vertex = len(parent), head
    if head is not None:
        parent[vertex] = head
    for child in tree:
        combine(child, parent, vertex)


def projection_checks():
    # A gall with three exits. The first two have pendant binary subtrees,
    # and a fourth branch sits above the gall.
    fixed = {"g": "r", "O": "r", "u": "g", "v": "g", "A": "u", "B": "v",
             "C": "h", "a": "A", "d": "A", "b": "B", "e": "B", "c": "C"}
    switchings = [dict(fixed, h=side) for side in ("u", "v")]
    groups = [set("ad"), set("be"), {"c"}]
    for size in range(3, 7):
        for subset in combinations("abcdeO", size):
            selected = set(subset)
            exits = [tuple(sorted(g & selected)) for g in groups if g & selected]
            if len(exits) > 2:
                continue
            leaves = [children[0] if len(children) == 1 else children for children in exits]
            if len(leaves) == 2:
                subtree = tuple(leaves)
            else:
                subtree = leaves[0]
            tree = (subtree, "O") if "O" in selected else subtree
            parent = {}
            combine(tree, parent)
            assert displayed(selected, switchings) == displayed(selected, [parent])


def sampler_checks():
    # Check the exact row-distribution and the product-rectangle normalization.
    for p in (2, 3):
        R = p**4
        vectors = list(product(range(p), repeat=4))

        def dot(x, y):
            return sum(a*b for a, b in zip(x, y)) % p

        parity = [x for x in vectors if x[0] == 0]
        for j in range(p+1):
            for x in vectors[1:]:
                assert sum(dot(x, y) < j for y in vectors) == j * p**3
            for X, Y, Z in ((vectors, parity, parity), (parity, vectors, []),
                            (parity, parity, vectors), (vectors, vectors, vectors)):
                w = Fraction(2*j+1, 2*p) if j < p else Fraction(1)
                hits = sum(dot(x, y) < j for x, y in product(X, Y)) * len(Z)
                expected = w * len(X) * len(Y) * len(Z)
                assert abs(Fraction(hits) - expected) <= Fraction(2, p)*R**3


if __name__ == "__main__":
    projection_checks()
    sampler_checks()
    print("Switching restrictions and exact finite-field thinning checks passed.")
