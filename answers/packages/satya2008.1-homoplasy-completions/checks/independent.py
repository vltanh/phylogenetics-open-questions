"""An exact oracle over labeled tree topologies and independent column assignments."""

from functools import cache
from itertools import combinations, product
from json import dumps
from random import Random

from complete import DIPLOID, HAPLOID, conflict_components, optimize


@cache
def rooted_binary_trees(labels):
    if len(labels) == 1:
        return labels
    root_label, *others = labels
    trees = []
    for size in range(len(others)):
        for chosen in combinations(others, size):
            a = rooted_binary_trees((root_label, *chosen))
            b = rooted_binary_trees(tuple(i for i in others if i not in chosen))
            trees.extend(product(a, b))
    return tuple(trees)


@cache
def fitch(tree, assignment):
    if isinstance(tree, int):
        return 1 << ((assignment >> tree) & 1), 0
    left, lb = fitch(tree[0], assignment)
    right, rb = fitch(tree[1], assignment)
    overlap = left & right
    return (overlap, lb + rb) if overlap else (left | right, lb + rb + 1)


@cache
def allowed_column(column, copies):
    return tuple(
        word for word in range(1 << (len(column) * copies))
        if all(symbol == "?" or
               sum((word >> (r * copies + j)) & 1 for j in range(copies)) == int(symbol)
               for r, symbol in enumerate(column))
    )


@cache
def costs(column, copies, require_mutation):
    assignments = allowed_column(column, copies)
    trees = rooted_binary_trees(tuple(range(len(column) * copies)))
    floor = int(require_mutation)
    return tuple(max(floor, min(fitch(tree, value)[1] for value in assignments)) for tree in trees)


def oracle(rows, copies, require_mutation):
    return min(map(sum, zip(*(costs(tuple(col), copies, require_mutation) for col in zip(*rows)))))


def potential_pair(rows, copies):
    first, second = tuple(zip(*rows))
    leaf_count = len(rows) * copies
    return any(
        len({((a >> t) & 1, (b >> t) & 1) for t in range(leaf_count)}) == 4
        for a in allowed_column(first, copies) for b in allowed_column(second, copies)
    )


def verify(rows, copies, require_mutation):
    score, phase, tree, groups = optimize(rows, copies == 2, require_mutation=require_mutation)
    assert score == oracle(rows, copies, require_mutation), (rows, score, require_mutation)
    assert sum(w for _, _, w in tree) == score
    assert all(
        symbol == "?" or sum((word >> k) & 1 for word in leaves) == int(symbol)
        for row, leaves in zip(rows, phase, strict=True) for k, symbol in enumerate(row)
    )
    assert all((u ^ v).bit_count() == w for u, v, w in tree)
    if require_mutation:
        changed = {k for u, v, _ in tree for k in range(len(rows[0])) if (u ^ v) & (1 << k)}
        assert changed == set(range(len(rows[0])))
    if len(rows[0]) == 2:
        assert (groups == [[0, 1]]) == potential_pair(rows, copies)


def main():
    for rows in product(("".join(row) for row in product("01?", repeat=2)), repeat=4):
        for required in (False, True):
            verify(rows, 1, required)
    rng = Random(1759)
    for _ in range(160):
        rows = tuple("".join(rng.choices("012?", k=3)) for _ in range(3))
        for required in (False, True):
            verify(rows, 2, required)
    fixtures = (
        (("??",), 1), (("??",), 2), (("??", "??"), 2),
        (("00", "00", "00", "00", "??", "??", "??", "??"), 1),
        (("0000", "1100", "0011", "1111"), 1),
        (("0010", "1110", "0000", "1100"), 1),
        (("00000", "22000", "00220", "22220"), 2),
        (("000",), 1), (("000",), 2),
    )
    for rows, copies in fixtures:
        for required in (False, True):
            verify(rows, copies, required)
    assert conflict_components(("??",), HAPLOID) == [[0], [1]]
    assert conflict_components(("??",), DIPLOID) == [[0], [1]]
    assert conflict_components(("??", "??"), DIPLOID) == [[0, 1]]
    try:
        optimize(("2",), diploid=False)
    except ValueError:
        pass
    else:
        raise AssertionError("invalid haploid dosage accepted")
    print(dumps({
        "exhaustive_four_haploid_rows": 3**8,
        "seeded_three_genotype_cases": 160,
        "boundary_fixtures": len(fixtures),
        "both_mutation_conventions": True,
    }, indent=2))


if __name__ == "__main__":
    main()
