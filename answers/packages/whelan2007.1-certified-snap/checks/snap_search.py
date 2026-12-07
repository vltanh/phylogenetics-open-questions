"""Exact fixed-fidelity CFN SNAP scoring and topology branch-and-bound."""

from dataclasses import dataclass
from functools import lru_cache
from heapq import heappop, heappush
from itertools import chain, count
from math import prod


@lru_cache(maxsize=None)
def leaf_mask(tree):
    if isinstance(tree, int):
        return 1 << tree
    return sum(leaf_mask(child) for child in tree)


def clade(children):
    children = tuple(sorted(children, key=leaf_mask))
    return children if len(children) != 1 else children[0]


def refinements(tree):
    """Resolve the first polytomy by splitting its child arms into two parts."""
    if isinstance(tree, int):
        return
    if len(tree) > 2:
        first, *rest = tree
        for subset in range((1 << len(rest)) - 1):
            left, right = [first], []
            for i, child in enumerate(rest):
                (left if subset & (1 << i) else right).append(child)
            yield clade((clade(left), clade(right)))
        return
    for i, child in enumerate(tree):
        versions = iter(refinements(child))
        first = next(versions, None)
        if first is not None:
            for version in chain((first,), versions):
                yield clade(tree[:i] + (version,) + tree[i+1:])
            return


def completions(tree):
    refinements_at_root = tuple(refinements(tree))
    if refinements_at_root:
        for child in refinements_at_root:
            yield from completions(child)
    else:
        yield tree


def geometry(tree):
    """Internal cut masks and unresolved arm masks. Leaf 0 is the outgroup."""
    universe = 1 | leaf_mask(tree)
    splits, unresolved = [], []

    def visit(node, at_root=False):
        if isinstance(node, int):
            return
        descendants = leaf_mask(node)
        if not at_root:
            splits.append(descendants)
        if len(node) > 2:
            unresolved.append((universe ^ descendants, *(leaf_mask(branch) for branch in node)))
        for child in node:
            visit(child)

    visit(tree, at_root=True)
    return tuple(splits), tuple(unresolved)


def parity(arms, marks):
    odd = sum((arm & marks).bit_count() % 2 for arm in arms)
    return len(arms) - 2 - odd // 2 if odd else 0


def moves(tree):
    """NNI neighbors, including reattachments across the outgroup-side edge."""
    if isinstance(tree, int):
        return
    for left, right in ((tree[0], tree[1]), (tree[1], tree[0])):
        if isinstance(left, int):
            continue
        a, b = left
        yield clade((a,clade((b,right))))
        yield clade((b,clade((a,right))))
        for child in moves(left):
            yield clade((child,right))


@dataclass
class Search:
    tree: tuple
    lower: int
    upper: int
    exact: bool
    bounds: int
    pruned: int
    exact_topologies: int
    expanded: int


class FixedCFN:
    def __init__(self, n, pendant, internal, pattern_counts):
        self.n = n
        self.sites = tuple(sorted(pattern_counts.items()))
        self.marks = tuple(mask for mask in range(1 << n) if mask.bit_count() % 2 == 0)
        self.maximum_internal = n - 3
        self.shift = pend_num, pend_den = pendant
        self.interior = inner_num, inner_den = internal
        self.scale = (1 << n) * pend_den ** n * inner_den ** self.maximum_internal
        self.terms = tuple(tuple(pend_num ** mask.bit_count()
                                 * pend_den ** (n-mask.bit_count())
                                 * inner_num ** k * inner_den ** (self.maximum_internal-k)
                                 for k in range(self.maximum_internal+1))
                           for mask in self.marks)
        self.signs = tuple(tuple(-1 if (site & mask).bit_count() % 2 else 1 for mask in self.marks)
                           for site, _ in self.sites)

    def ranges(self, tree):
        cuts, unresolved = geometry(tree)
        ranges = []
        for mask, terms in zip(self.marks, self.terms):
            odd = sum((cut & mask).bit_count() % 2 for cut in cuts)
            additional = sum(parity(arms, mask) for arms in unresolved)
            ranges.append((terms[odd+additional], terms[odd]))
        return tuple(ranges), not unresolved

    def site_upper(self, tree):
        ranges, exact = self.ranges(tree)
        bound = tuple(min(self.scale, sum(hi if sign > 0 else -lo
                                         for sign,(lo,hi) in zip(signs,ranges)))
                      for signs in self.signs)
        return bound, exact

    def bound(self, tree):
        upper, exact = self.site_upper(tree)
        return prod(value ** count for value, (_,count) in zip(upper,self.sites)), exact

    def search(self, partial, incumbent, budget=None, block_bound=None):
        full_mask = (1 << self.n) - 2
        cuts, unresolved = geometry(incumbent)
        if (leaf_mask(incumbent) != full_mask or leaf_mask(partial) != full_mask or unresolved
                or not set(geometry(partial)[0]).issubset(cuts)):
            raise ValueError('Incumbent must be a binary refinement of the partial core.')
        value, exact = self.bound(incumbent)
        assert exact
        stats = Search(incumbent, value, value, False, 0, 0, 1, 0)
        pending = []
        identifiers = count()

        def consider(tree):
            cap, complete = self.bound(tree)
            stats.bounds += 1
            if not complete and block_bound is not None and cap > stats.lower:
                cap = min(cap, block_bound(tree))
            if complete:
                stats.exact_topologies += 1
                if cap > stats.lower:
                    stats.lower, stats.tree = cap, tree
            elif cap > stats.lower:
                heappush(pending, (-cap, next(identifiers), tree))
            else:
                stats.pruned += 1

        consider(partial)
        while pending and -pending[0][0] > stats.lower:
            if budget is not None and stats.expanded >= budget:
                break
            _, _, parent = heappop(pending)
            stats.expanded += 1
            for refined in refinements(parent):
                consider(refined)
        stats.upper = max(stats.lower, -pending[0][0] if pending else stats.lower)
        stats.exact = stats.upper == stats.lower
        if stats.exact:
            stats.pruned += len(pending)
        return stats
