"""Regression tests and an audit of possible expensive calls at each overlap."""
from functools import reduce
from itertools import combinations
from random import Random

from direct import forests, test_pair, trees
from solve import choose, separate, separator
from trees import parse, spans


def caterpillar(seq):
    return parse(reduce(lambda x, y: (x, y), seq))


def inspect(t, u):
    if any(1 < len(s) < len(t.leaves)-1 for s in t.sides & u.sides):
        return
    if choose(t, u)[0] != 2:
        return
    for cherry in t.cherries():
        groups = u.arms(cherry)
        if not t.overlap(groups):
            blocked = [separator(t, cherry, g, tuple(h for h in groups if h != g))
                       for g in groups]
            assert sum(map(bool, blocked)) >= 2
        for x, y in combinations(range(3), 2):
            for edge in t.edges():
                if not (spans(groups[x], edge) and spans(groups[y], edge)):
                    continue
                jobs = set()
                for g in groups:
                    parents = tuple(h | cherry if g == h else h for h in groups)
                    for index in (x, y):
                        for children in separate(u, parents[index], edge, 1):
                            parts = parents[:index] + children + parents[index+1:]
                            if t.overlap(parts):
                                continue
                            bad = [z for z in parts if t.restrict(z) != u.restrict(z)]
                            if len(bad) == 1:
                                jobs.add(bad[0])
                assert len(jobs) <= 4


def suite():
    for n in range(4, 7):
        ts = trees(n)
        stats = list(map(forests, ts))
        for i, t in enumerate(ts):
            for j in range(i+1):
                test_pair(t, ts[j], stats[i], stats[j])
    rng = Random(819)
    ts = trees(7)
    for _ in range(140):
        t, u = rng.sample(ts, 2)
        test_pair(t, u, forests(t), forests(u))
    for n in (8, 9):
        t = caterpillar(range(n))
        index = forests(t)
        for _ in range(10):
            seq = [2, 4, 0, n-2, 1, n-1, n-5, n-3] if n == 8 else [
                2, 4, 0, 3, 1, n-2, n-4, n-1, n-3]
            if n == 8:
                for i, j in ((0, 1), (2, 4), (3, 5), (6, 7)):
                    if rng.randrange(2):
                        seq[i], seq[j] = seq[j], seq[i]
            else:
                rng.shuffle(seq)
            u = caterpillar(seq)
            if n == 8:
                assert choose(t, u)[0] == 2
            inspect(t, u)
            inspect(u, t)
            test_pair(t, u, index, forests(u))

    # A common nontrivial split with different labelled resolutions on each side.
    t = parse((((0, 1), (2, 3)), ((4, 5), (6, 7))))
    u = parse((((0, 2), (1, 3)), ((4, 6), (5, 7))))
    test_pair(t, u, forests(t), forests(u))
    print("Exhaustive cut comparison, budget boundaries and overlap charges passed.")


if __name__ == "__main__":
    suite()
