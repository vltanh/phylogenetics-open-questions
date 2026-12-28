"""Exact cherry-picking covers for simple binary references of arbitrary level."""

from dataclasses import dataclass
from functools import cache
from itertools import combinations, product

from network import Network
from network_targets import restriction, simplify


@dataclass(frozen=True)
class Answer:
    """An optimal portfolio, or a target that no admissible row covers."""
    rows: tuple | None
    missing: Network | None

    @property
    def minimum(self):
        return None if self.rows is None else len(self.rows)


def reductions(net, *, tree_child=False):
    """Enumerate effective reductions, pruning forbidden second coordinates."""
    net.check_binary()

    def step(current, prefix, forbidden):
        if not current.arcs:
            yield prefix, current.root
        for x, y in current.pairs:
            if y in forbidden:
                continue
            blocked = forbidden | {x} if tree_child else forbidden
            yield from step(current.pick((x, y)), prefix + ((x, y),), blocked)

    yield from step(net, (), frozenset())


def _validate_family(family):
    if family not in {"all", "orchard", "tree_child"}:
        raise ValueError("expected all, orchard or tree_child")


def tcs_survival_obstruction(net):
    """A singleton below a lowest reticulation, or None on a tree."""
    net.check_binary()
    if not net.reticulations:
        return None
    hybrid = net.reticulations[0]
    while True:
        below = net.descendants(hybrid)
        lower = below.intersection(net.reticulations)
        if not lower:
            return Network(min(net.leaves & below), frozenset())
        hybrid = min(lower)


def targets(net, family="all"):
    """Enumerate normalized representatives of a partial switching on a leaf subset."""
    net.check_binary()
    _validate_family(family)
    variants = [[None, *((p, h) for p in net.parents[h])] for h in net.reticulations]
    seen = set()
    leaves = sorted(net.leaves)
    for size in range(1, len(leaves) + 1):
        for subset in combinations(leaves, size):
            for drop in product(*variants):
                t = restriction(net, subset, (e for e in drop if e is not None))
                if t in seen:
                    continue
                seen.add(t)
                if family == "tree_child" and not t.tree_child:
                    continue
                if family == "orchard" and next(reductions(t), None) is None:
                    continue
                yield t


def exact_cover(net, *, family="all", tree_child=False, survival=False):
    """Solve the residual set cover recurrence, with no level restriction.

    The family selects the targets. The tree_child flag constrains the full
    sequence and survival requires the final labels to agree.
    """
    if tree_child and survival:
        _validate_family(family)
        missing = tcs_survival_obstruction(net)
        if missing is not None:
            return Answer(None, missing)
    query = tuple(targets(net, family))
    if not query:
        return Answer((), None)

    actions = {}
    for moves, survivor in reductions(net, tree_child=tree_child):
        bits = 0
        for i, target in enumerate(query):
            final = simplify(target, moves)
            if not final.arcs and (not survival or final.root == survivor):
                bits |= 1 << i
        if bits:
            actions.setdefault(bits, moves)

    choices = [[] for _ in query]
    for bits in sorted(actions, key=int.bit_count, reverse=True):
        for i, bucket in enumerate(choices):
            if bits & (1 << i) and not any(bits & other == bits for other in bucket):
                bucket.append(bits)
    for target, bucket in zip(query, choices, strict=True):
        if not bucket:
            return Answer(None, target)

    @cache
    def visit(left):
        if not left:
            return ()
        pivot = min((i for i in range(len(query)) if left & (1 << i)),
                    key=lambda i: len(choices[i]))
        return min(((actions[bits],) + visit(left & ~bits) for bits in choices[pivot]),
                   key=len)

    return Answer(visit((1 << len(query)) - 1), None)
