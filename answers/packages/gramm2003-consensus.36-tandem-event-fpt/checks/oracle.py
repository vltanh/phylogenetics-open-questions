"""Compare breadth-first event schedules and exhaustive word costs with site scores."""
from itertools import product

from verify import forward, site


WORDS = tuple(product(range(2), repeat=2))
COSTS = (((0, 2), (5, 1)), ((2, 1), (4, 0)))


def states(budget, bound):
    depth = [((), (0,), ())]
    for _ in range(budget + 1):
        yield from depth
        successors = []
        for widths, living, edges in depth:
            for start in range(len(living)):
                limit = min(bound, len(living) - start)
                for width in range(1, limit + 1):
                    parents = living[start:start + width]
                    children = tuple(range(len(edges) + 1, len(edges) + 2 * width + 1))
                    new_living = living[:start] + children + living[start + width:]
                    new_edges = edges + tuple(zip(parents * 2, children))
                    successors.append((widths + (width,), new_living, new_edges))
        depth = successors


def exhaustive(living, edges, words):
    internal = sorted(set(range(len(edges) + 1)) - set(living))
    leaves = dict(zip(living, words))
    return min(
        sum(COSTS[p][labels[parent][p]][labels[child][p]]
            for parent, child in edges for p in range(len(COSTS)))
        for assignment in product(WORDS, repeat=len(internal))
        for labels in [leaves | dict(zip(internal, assignment))]
    )


def shape(living, edges):
    nodes = dict(zip(living, range(len(living))))
    children = {}
    for parent, child in edges:
        children.setdefault(parent, []).append(child)
    for parent in sorted(children, reverse=True):
        nodes[parent] = tuple(nodes[child] for child in children[parent])
    return nodes[0]


def charge(width):
    return width**2 + 1


def verify():
    for budget, bound in product(range(4), repeat=2):
        reached = list(states(budget, bound))
        assert len(reached) <= (budget + 1) * 2 ** (budget * (budget - 1))
        for n in range(1, 9):
            scheduled = [(w, living, edges) for w, living, edges in reached if len(living) == n]
            reference = forward(((),), n, bound, budget)
            assert {(shape(living, edges), widths) for widths, living, edges in scheduled} == reference
            patterns = [tuple(WORDS[(i + n) % 4] for i in range(n)), (WORDS[0],) * n]
            for words in patterns:
                direct = [(max(w, default=0), sum(map(charge, w)) + exhaustive(living, edges, words))
                          for w, living, edges in scheduled]
                factorized = [
                    (max(w, default=0), sum(map(charge, w)) + sum(
                        min(site(tree, tuple(word[p] for word in words), costs))
                        for p, costs in enumerate(COSTS)
                    ))
                    for tree, w in reference
                ]
                for maximum in [None, *range(bound + 1)]:
                    lhs = min((score for block, score in direct if maximum in (None, block)), default=None)
                    rhs = min((score for block, score in factorized if maximum in (None, block)), default=None)
                    assert lhs == rhs, (n, budget, bound, maximum, words, lhs, rhs)
    print("Schedule and whole-word scoring oracle passed.")


if __name__ == "__main__":
    verify()
