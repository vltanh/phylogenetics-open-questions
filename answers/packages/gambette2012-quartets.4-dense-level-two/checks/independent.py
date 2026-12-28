"""Independent circular-order checks for the theta anchor table and reduction."""

from collections import defaultdict
from itertools import combinations, permutations, product

from reduce import anchor_pairs, colored_arms, pairing, two_per_cell_instance
from verify import displayed


def support(q):
    return frozenset(q[0] + q[1])


def cyclic_or_three_arm(layout, quartet):
    labels = support(quartet)
    nonempty = [tuple(label for label in arm if label in labels) for arm in layout]
    nonempty = [arm for arm in nonempty if arm]
    if len(nonempty) == 3:
        return True
    cycle = nonempty[0] if len(nonempty) == 1 else nonempty[0] + nonempty[1][::-1]
    a, b, c, d = cycle
    return quartet != pairing(a, c, b, d)


def check_anchor_table():
    cells = defaultdict(set)
    for quartet in two_per_cell_instance(0, ()):
        cells[support(quartet)].add(quartet)
    assert set(cells) == {frozenset(cell) for cell in combinations(range(6), 4)}
    assert all(len(resolutions) == 2 for resolutions in cells.values())
    matches = set().union(*cells.values())
    accepted = set()
    for order in permutations(range(6)):
        for left in range(7):
            for right in range(left, 7):
                layout = (order[:left], order[left:right], order[right:])
                analytic = all(cyclic_or_three_arm(layout, q) for q in matches)
                paths = all(displayed(layout, q) for q in matches)
                assert analytic == paths
                if analytic:
                    accepted.add(layout)
    expected = set(permutations(anchor_pairs(0)))
    expected |= {tuple(arm[::-1] for arm in layout) for layout in expected}
    assert accepted == expected


def check_witnesses():
    # Loop over all assignments, including assignments that are not proper for any
    # one fixed graph. Generate the maximal graph permitted by each assignment.
    for n in range(6):
        for assignment in product(range(3), repeat=n):
            edges = [(x, y) for x, y in combinations(range(n), 2)
                     if assignment[x] != assignment[y]]
            layout = colored_arms(assignment)
            quartet_set = two_per_cell_instance(n, edges)
            cells = defaultdict(set)
            for quartet in quartet_set:
                assert cyclic_or_three_arm(layout, quartet)
                cells[support(quartet)].add(quartet)
            assert set(cells) == {frozenset(cell) for cell in combinations(range(n + 6), 4)}
            assert all(len(resolutions) <= 2 for resolutions in cells.values())


if __name__ == "__main__":
    check_anchor_table()
    check_witnesses()
    print("Cyclic and disjoint-path checks agree on the anchor table and colored witnesses")
