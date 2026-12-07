"""Direct phase enumeration and rooted set inclusion checks on synthetic matrices."""
from itertools import combinations, product
from random import Random

from noisy_pph import solve


def compatible(copies, ancestor):
    supports = [
        {i for i, copy in enumerate(copies) if copy[j] != ancestor[j]}
        for j in range(len(ancestor))
    ]
    return all(a <= b or b <= a or a.isdisjoint(b) for a, b in combinations(supports, 2))


def oracle(costs, root):
    width = len(costs[0]) if costs else len(root or ())
    words = list(product(range(2), repeat=width))
    options = []
    for row in costs:
        finite = []
        for first, second in product(words, repeat=2):
            charge = [cell[a if a == b else 2] for cell, a, b in zip(row, first, second)]
            if all(cost is not None for cost in charge):
                finite.append(((first, second), sum(charge)))
        options.append(finite)

    best = None
    for solution in product(*options):
        copies = [word for pair, _ in solution for word in pair]
        ancestor = root if root is not None else (copies[0] if copies else ())
        if compatible(copies, ancestor):
            value = sum(cost for _, cost in solution)
            if best is None or value < best:
                best = value
    return best


def check_witness(data, root):
    best = oracle(data, root)
    for eager in (False, True):
        result = solve(data, root, eager=eager)
        if best is None:
            assert result is None
            continue
        assert result["cost"] == best
        tree = result["tree"]
        assert tree["vertices"][0] == tree["root"]
        if root is not None:
            assert tree["root"] == root
        reached = {0}
        sites = set()
        for parent, child, j in tree["edges"]:
            assert parent in reached and child not in reached and j not in sites
            assert [k for k, pair in enumerate(zip(tree["vertices"][parent], tree["vertices"][child]))
                    if pair[0] != pair[1]] == [j]
            reached.add(child)
            sites.add(j)
        assert reached == set(range(len(tree["vertices"])))
        assert result["haplotypes"] == [
            tuple(tree["vertices"][vertex] for vertex in pair) for pair in tree["samples"]
        ]
        genotype_rows = [
            tuple(a if a == b else 2 for a, b in zip(first, second))
            for first, second in result["haplotypes"]
        ]
        assert genotype_rows == result["corrected"]
        assert sum(cell[call] for row, calls in zip(data, genotype_rows)
                   for cell, call in zip(row, calls)) == best


def verify():
    huge = 10**42
    for data, root in (([], None), ([], (0, 1, 0)), ([[], []], ()),
                       ([[(None, None, None)]], None), ([[(None, huge, None)]], (1,))):
        check_witness(data, root)

    random = Random(1071)
    for i in range(60):
        data = [[tuple(random.choice((None, 0, 1, 3, huge)) for _ in range(3))
                 for _ in range(3)] for _ in range(2)]
        root = None if i % 2 else tuple(random.randrange(2) for _ in range(3))
        check_witness(data, root)

    for cells in product(range(2), repeat=6):
        data = [cells[:3], cells[3:]]
        fixed = solve(data, (0, 0, 0))["cost"]
        for threshold in range(3):
            anchored = solve(data + [(0, 0, 0)] * (threshold + 1))["cost"]
            assert (anchored <= threshold) == (fixed <= threshold)


if __name__ == "__main__":
    verify()
    print("Direct phase and free-ancestry anchor checks passed.")
