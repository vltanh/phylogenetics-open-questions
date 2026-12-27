"""Polynomial-delay generation of temporal topologies by their greedy schedules.

A synchronous component has a pivot input below its last reticulation.
Each arm is the ordinary child of one tree parent in that component.
The shape is the unordered binary merge tree on the arms.
"""

from itertools import combinations
from typing import NamedTuple


class Block(NamedTuple):
    pivot: int
    arms: tuple
    shape: tuple

    def inputs(self):
        if not self.pivot:
            return self.arms
        return tuple(sorted((self.pivot,) + self.arms))

    def fire(self, active):
        kept = set(active).difference(self.inputs())
        if not self.pivot:
            a, b = self.arms
            return tuple(sorted(kept | {a | b}))
        return tuple(sorted(kept | {a | self.pivot for a in self.arms}))


def insertions(tree, leaf):
    """Attach the largest leaf above any node. The left branch has smaller minimum."""
    yield tree, (leaf,)
    if len(tree) == 2:
        for left in insertions(tree[0], leaf):
            yield left, tree[1]
        for right in insertions(tree[1], leaf):
            yield tree[0], right


def shapes(arms):
    if len(arms) == 1:
        yield (arms[0],)
    else:
        for tree in shapes(arms[:-1]):
            yield from insertions(tree, arms[-1])


def decorated(inputs):
    if len(inputs) == 2:
        yield Block(0, inputs, ())
        return
    for pivot in inputs:
        arms = tuple(a for a in inputs if a != pivot)
        for tree in shapes(arms):
            yield Block(pivot, arms, tree)


def supports(active, fresh, size):
    """Start each group with a support containing a fresh cluster."""
    old = tuple(a for a in active if a != fresh)
    for common in combinations(old, size - 1):
        yield tuple(sorted(common + (fresh,)))
        for last in old:
            if last > common[-1]:
                yield common + (last,)


def capacity(width, limit):
    return sum(min(i, limit) for i in range(width - 1))


def schedules(n, budget, limit=1, *, greedy=True):
    """Yield each unranked topology once. With greedy=False yield all event orders."""
    if n < 1 or limit < 0 or not 0 <= budget <= capacity(n, limit):
        raise ValueError("infeasible parameters")
    initial = tuple(1 << i for i in range(n))

    def search(active, remaining, fresh, history, events):
        m = len(active)
        if m == 1:
            assert remaining == 0
            yield events
            return
        lo = max(0, remaining - capacity(m - 1, limit))
        hi = min(m - 2, limit, remaining)
        for weight in range(lo, hi + 1):
            groups = (supports(active, fresh, weight + 2) if greedy
                      else combinations(active, weight + 2))
            for inputs in groups:
                if greedy and any(set(inputs) <= old and inputs <= chosen
                                  for old, chosen in history):
                    continue
                more = history + ((set(active), inputs),)
                for event in decorated(inputs):
                    following = event.fire(active)
                    new = min(set(following).difference(active))
                    assert all(new not in old for old, _ in more)
                    yield from search(following, remaining - weight, new, more, events + (event,))

    yield from search(initial, budget, initial[0], (), ())


def network(n, word):
    """Return the root, taxon vertices in label order, and directed arcs."""
    active = {1 << i: i for i in range(n)}
    arcs = []
    next_id = n
    for event in word:
        children = {i: active.pop(i) for i in event.inputs()}
        if not event.pivot:
            a, b = event.arms
            active[a | b] = next_id
            arcs.extend([(next_id, children[a]), (next_id, children[b])])
            next_id += 1
            continue

        def build(tree):
            nonlocal next_id
            if len(tree) == 1:
                a, = tree
                node = next_id
                next_id += 1
                active[a | event.pivot] = node
                arcs.append((node, children[a]))
                return node
            left, right = map(build, tree)
            node = next_id
            next_id += 1
            arcs.extend([(left, node), (right, node)])
            return node

        arcs.append((build(event.shape), children[event.pivot]))
    assert set(active) == {(1 << n) - 1}
    return next(iter(active.values())), tuple(range(n)), tuple(arcs)
