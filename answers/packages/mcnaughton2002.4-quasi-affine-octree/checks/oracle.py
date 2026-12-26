"""Forward alignment DAG and dynamic octree structure checks on synthetic words."""

from itertools import combinations, product
from random import Random

from align import Octree, Problem, ProjectedBound, astar, render


def forward_score(problem, start, before):
    k = len(problem.rows)
    best = {start: {before: 0}}
    for x in product(*(range(i, length + 1) for i, length in zip(start, problem.goal))):
        if x == problem.goal:
            return min(best[x].values())
        available = [i for i in range(k) if x[i] < problem.goal[i]]
        for n in range(1, len(available) + 1):
            for selected in combinations(available, n):
                current = tuple(i in selected for i in range(k))
                successor = tuple(xi + bit for xi, bit in zip(x, current))
                target = best.setdefault(successor, {})
                for previous, prefix in best[x].items():
                    value = prefix
                    for i, j in combinations(range(k), 2):
                        if current[i] and current[j]:
                            charge = problem.substitution(problem.rows[i][x[i]], problem.rows[j][x[j]])
                        elif current[i] != current[j]:
                            charge = problem.extension
                            if (current[i], current[j]) != (previous[i], previous[j]):
                                charge += problem.opening
                        else:
                            charge = 0
                        value += problem.weights[i, j] * charge
                    if current not in target or value < target[current]:
                        target[current] = value
    raise AssertionError("the full coordinate is reachable")


def check_shells(tree):
    block = tree.root
    while block.children is not None:
        assert block.table is None
        for child in block.children:
            shell = set(product(*(range(lo, min(hi + 1, goal) + 1)
                                  for lo, hi, goal in zip(child.low, child.high, tree.problem.goal))))
            interior = set(product(*(range(lo, hi + 1) for lo, hi in zip(child.low, child.high))))
            assert child.halo.keys() == shell - interior
            if child is not block.selected:
                assert child.children is child.table is None
        block = block.selected
    assert block.table is not None
    assert len(block.table) <= tree.leaf_side**3


def verify():
    random = Random(1048)
    substitution = lambda a, b: -3 if a == b else 5 if a < b else 2
    for k in range(6):
        for _ in range(10):
            rows = tuple("".join(random.choices("AB", k=random.randrange(4))) for _ in range(k))
            weights = {pair: random.randrange(4) for pair in combinations(range(k), 2)}
            p = Problem(rows, substitution, random.randrange(5), random.randrange(-3, 4), weights)
            groups = [(0, 1, 2), (2, 3, 4)] if k == 5 else [(0, 1, 2)] if k >= 3 else []
            score, trace = astar(p, ProjectedBound(p, groups, leaf_side=1))
            assert score == forward_score(p, p.start, (False,) * k)
            assert tuple(word.replace("-", "") for word in render(rows, trace)) == rows
            if k != 3:
                continue
            tree = Octree(p, leaf_side=1)
            for coordinate in list(product(*(range(m + 1) for m in p.goal)))[::-1]:
                values = tree.values(coordinate)
                assert values == tuple(
                    forward_score(p, coordinate, tuple(bool(mask & (1 << i)) for i in range(k)))
                    for mask in range(1 << k)
                )
                check_shells(tree)


if __name__ == "__main__":
    verify()
    print("Forward shortest paths and octree shell retention matched.")
