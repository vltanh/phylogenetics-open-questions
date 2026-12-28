"""Independent cut enumeration on binary brackets, including disconnected inputs."""
from functools import cache
from itertools import combinations, product
from random import Random

from solve import minimum as reference
from fast import minimum as linear


@cache
def rooted(labels):
    if len(labels) == 1:
        return (labels[0],)
    out = []
    for k in range(len(labels) - 1):
        for left in combinations(labels[1:], k):
            a = (labels[0],) + left
            b = tuple(x for x in labels if x not in a)
            out.extend(product(rooted(a), rooted(b)))
    return tuple(out)


def trees(n, oriented):
    leaves = tuple(range(n))
    if oriented:
        return rooted(leaves)
    return [(0, t) for t in rooted(leaves[1:])]


@cache
def cuts(t):
    """Enumerate sets of components by disconnecting either or both child edges."""
    if type(t) is int:
        return ((frozenset({t}), frozenset()),)
    choices = set()
    for (a, f), (b, g) in product(cuts(t[0]), cuts(t[1])):
        for keep_a, keep_b in product((True, False), repeat=2):
            s = frozenset()
            done = f | g
            for keep, block in ((keep_a, a), (keep_b, b)):
                if not block:
                    continue
                if keep:
                    s |= block
                else:
                    done |= {block}
            choices.add((s, done))
    return tuple(choices)


def restricted(t, group):
    if type(t) is int:
        return t if t in group else None
    left, right = (restricted(x, group) for x in t)
    if left is None:
        return right
    if right is None:
        return left
    return frozenset((left, right))


def signature(t, group, oriented):
    if oriented or len(group) < 4:
        return restricted(t, group) if oriented else group
    # Each quartet of a suppressed tree has exactly one split into two pairs.
    result = {}
    for q in combinations(sorted(group), 4):
        sub = restricted(t, q)
        side = next(x for x in sub if type(x) is frozenset)
        if len(side) == 2 and all(type(x) is int for x in side):
            pair = side
        else:
            pair = next(x for x in side if type(x) is frozenset)
        result[q] = pair if q[0] in pair else frozenset(q) - pair
    return frozenset(result.items())


@cache
def single(t, oriented):
    groups = {done | {s} if s else done for s, done in cuts(t)}
    signatures = {g: signature(t, g, oriented) for row in groups for g in row}
    return frozenset(frozenset((g, signatures[g]) for g in row) for row in groups)


def verify(forests, oriented):
    common = None
    for forest in forests:
        valid = {frozenset.union(*entry) for entry in
                 product(*(single(t, oriented) for t in forest))}
        common = valid if common is None else common & valid
    best = min(map(len, common))
    for minimum in (reference, linear):
        part = minimum(forests, best, oriented)
        assert part is not None and len(part) == best, (forests, oriented, best, part)
        assert any(frozenset(g for g, _ in row) == frozenset(part) for row in common)
        assert minimum(forests[::-1], best - 1, oriented) is None


def suite():
    rng = Random(831)
    for oriented in (False, True):
        small = trees(4 if oriented else 5, oriented)
        for k in (2, 3, 4):
            for sample in combinations(small, k):
                verify([[t] for t in sample], oriented)
        medium = trees(5 if oriented else 6, oriented)
        for t, u in combinations(medium, 2):
            verify([[t], [u]], oriented)
        large = trees(6 if oriented else 7, oriented)
        for _ in range(120):
            verify([[t] for t in rng.sample(large, rng.randint(2, 5))], oriented)
        for _ in range(130):
            forests = []
            for _ in range(rng.randint(2, 5)):
                labels = list(range(7))
                rng.shuffle(labels)
                end = rng.randint(1, 6)
                forests.append([rng.choice(rooted(tuple(z))) for z in (labels[:end], labels[end:])])
            verify(forests, oriented)
        single.cache_clear()
        cuts.cache_clear()
    tall = 0
    for leaf in range(1, 5000):
        tall = (leaf, tall)
    for oriented in (True, False):
        assert linear([[tall], [tall]], 1, oriented) == [frozenset(range(5000))]
    print("Optimal partitions, agreement topologies, infeasible budgets and tall trees passed.")


if __name__ == "__main__":
    suite()
