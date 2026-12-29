from itertools import combinations
from random import Random

from reduce import (
    clades,
    convert,
    factors,
    graft,
    hybrid,
    leaves,
    node,
    restrict,
    shared_proper,
    triplets,
)


def trees(X):
    if len(X) == 1:
        yield next(iter(X))
        return
    for size in range(1, len(X)):
        for extra in combinations(sorted(X - {min(X)}), size - 1):
            left = {min(X), *extra}
            for a in trees(left):
                for b in trees(X - left):
                    yield node(a, b)


def partitions(labels):
    if not labels:
        yield []
        return
    x, *rest = labels
    for existing in partitions(rest):
        yield [{x}] + existing
        for i, block in enumerate(existing):
            yield existing[:i] + [block | {x}] + existing[i + 1 :]


def agreement(t, blocks):
    tree = node(t, -1)
    C = clades(tree)
    roots = [min((s for s in C if block <= s), key=len) for block in blocks]
    paths = [
        {s for s in C if s <= r and bool(s & block)} for block, r in zip(blocks, roots)
    ]
    if any(a & b for a, b in combinations(paths, 2)):
        return None
    edges = {
        (i, j)
        for i, path in enumerate(paths)
        for j, r in enumerate(roots)
        if i != j and any(r <= z < roots[i] for z in path)
    }
    return ([restrict(tree, x) for x in blocks], edges)


def acyclic(edges, n):
    remaining = set(range(n))
    while remaining:
        roots = {
            x for x in remaining if not any(a in remaining and b == x for a, b in edges)
        }
        if not roots:
            return False
        remaining -= roots
    return True


def maf(a, b):
    best = len(leaves(a))
    for blocks in partitions([-1, *sorted(leaves(a))]):
        if len(blocks) - 1 >= best:
            continue
        x = agreement(a, blocks)
        y = agreement(b, blocks)
        if x and y and x[0] == y[0] and acyclic(x[1] | y[1], len(blocks)):
            best = len(blocks) - 1
    return best


def run():
    rng = Random(673)
    exact = struct = forest = 0
    for n in range(2, 8):
        sample = list(trees(set(range(n)))) if n <= 6 else []
        if n <= 4:
            pairs = [(x, y) for x in sample for y in sample]
        elif n <= 6:
            pairs = [(rng.choice(sample), rng.choice(sample)) for _ in range(36)]
        else:
            base = [node(node(0, 1), 2), node(node(0, 2), 1)]
            pairs = [
                (
                    graft(graft(x, 0, node(3, node(4, 5))), 2, node(6, 7)),
                    graft(graft(y, 0, node(5, node(3, 4))), 2, node(6, 7)),
                )
                for x in base
                for y in base
            ]
        for a, b in pairs:
            h = hybrid(a, b)
            parts = factors(a, b)
            assert h == sum(hybrid(x, y) for x, y in parts)
            if n <= 5:
                assert maf(a, b) == h
                forest += 1
            for m, precise in ((1, True), (1, False), (2, True), (2, False), (3, True)):
                A, B = convert(a, b, m, exact=precise)
                assert (
                    len(leaves(A))
                    == len(leaves(B))
                    == m * (len(leaves(a)) - 1) + 2 + precise
                )
                assert not shared_proper(A, B)
                X = leaves(A)
                T = triplets(A) | triplets(B)
                assert all(
                    1
                    <= sum(
                        (min(set(cell) - {c}), max(set(cell) - {c}), c) in T
                        for c in cell
                    )
                    <= 2
                    for cell in combinations(X, 3)
                )
                struct += 1
                if len(X) <= 9:
                    opt = hybrid(A, B)
                    assert m * h <= opt <= m * h + 1
                    if precise:
                        assert opt == m * h + 1
                        if len(X) <= 6:
                            assert maf(A, B) == opt
                            forest += 1
                    elif m >= 2:
                        assert opt // m == h
                    exact += 1
    print(
        f"Structural checks {struct}, hybrid optima {exact}, agreement forests {forest}"
    )


if __name__ == "__main__":
    run()
